(** * Downgrade: the translator that does not check its rendering

    Gap 6 of [docs/modeling-gaps.md], the last open part.  [DowngradeAgree]
    and [DowngradeChunked] prove agreement for a translator that checks,
    before writing, that its HTTP/1.1 rendering is in the strict grammar
    ([h1_ok], [h1_ok_ch]).  A real translator may not check: what does a
    back end do with a rendering that is *not* in the strict grammar --
    a field value with a CTL octet, a [:path] with a space, a request
    without [:authority]?  The question is whether such a rendering is
    only ever refused, or can be cut at a different boundary.

    The answer, for the [BfClFromData] framing:

    - [unchecked_boundary]: for every message profile, every back-end
      profile and every accepted HTTP/2 message, if the back end accepts
      a request from the rendering at all, and does not read its method
      as CONNECT, then it reads the translated content exactly and stops
      exactly where the rendering ends.  The proof does not assume
      [h1_ok]: it shows that the head is cut into lines at the
      translator's own CRLFs (HTTP/2 field values and pseudo-header
      values cannot carry CR or LF, RFC 9113 §8.2.1), that no line is
      read as obs-fold, a whitespace line or a colon-with-whitespace line
      (field names start with a byte above 0x20), that no field is read
      as Transfer-Encoding (RFC 9113 §8.2.2 forbids it), and that the
      translator's own Content-Length is one of the elements every
      [Body] derivation must agree with.
    - [unchecked_method_strict_rl], [unchecked_method_class]: the method
      the back end reads is the [:method] the front end accepted, when
      the back end parses the request line strictly (single SP, the
      default), or when the front end checks pseudo-header values at
      least by byte class ([PlByteClass], [PlSyntax]).
    - [unchecked_no_resplit]: hence, under either condition, a message
      whose [:method] is not CONNECT is never re-split.
    - The exception is real.  [ex_method_ws_connect]: a front end at
      [PlFieldValue] accepts [:method = "CONNECT<HTAB>a:80"] with an
      empty [:path] under a non-http scheme; a back end that parses the
      request line on whitespace ([lenient_request_line], RFC 9112 §3
      MAY) reads [CONNECT a:80 HTTP/1.1], and everything after the head
      -- the DATA the front end sent as *content* -- is no longer
      content.  [ex_method_ws_smuggles] computes the result: the back end
      takes two requests where the front end forwarded one.  Both
      choices are inside the RFCs, so this is an RFC-level downgrade
      smuggling witness for the unchecked translator; the checked
      translator refuses it ([ex_method_ws_not_clean]).
    - [ex_connect_path_smuggles]: the same with [:method = CONNECT] and
      [:path = "a:80"].  RFC 9113 §8.5 makes such a message malformed
      (a CONNECT request carries no [:path]); [H2Msg.accept] predates the
      CONNECT model and lets it through.  [H2Connect] closes it.

    Scope: [BfClFromData].  [BfChunked] adds a chunk parser on arbitrary
    trailer fields and is not covered here; its checked form is
    [DowngradeChunked]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Stream H1Ser Client.
From FvHttp Require Import Downgrade H2Msg H2Trans Locality DowngradeAgree.
Import ListNotations.

(** ** Byte facts *)

Definition nb (b : byte) : bool := negb (byte_eqb b CR) && negb (byte_eqb b LF).

Lemma value_min_nb b : value_byte_min b = true -> nb b = true.
Proof. destruct b; reflexivity || discriminate. Qed.

Lemma name_min_facts b : name_byte_min b = true ->
  nb b = true /\ is_sp_htab b = false /\ byte_eqb b COLON = false /\ lower_byte b = b.
Proof. destruct b; (intros H; discriminate H) || (intros _; repeat split; reflexivity). Qed.

Lemma pct_nb b : forallb nb (pct b) = true.
Proof. destruct b; reflexivity. Qed.

Lemma forallb_app_iff {A} (f : A -> bool) l1 l2 :
  forallb f (l1 ++ l2) = true <-> forallb f l1 = true /\ forallb f l2 = true.
Proof. rewrite forallb_app. apply andb_true_iff. Qed.

Lemma forallb_filter {A} (f g : A -> bool) l : forallb f l = true -> forallb f (filter g l) = true.
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn [forallb filter].
  intros H. apply andb_true_iff in H as [Ha Hl]. destruct (g a); [cbn [forallb]; rewrite Ha|]; auto.
Qed.

Lemma map_sub_nocr u : forallb nb u = true -> map (sub_byte CR SP) u = u.
Proof.
  induction u as [|b u IH]; [reflexivity|]. cbn [forallb map]. intros H.
  apply andb_true_iff in H as [Hb Hu]. unfold nb in Hb. apply andb_true_iff in Hb as [Hb _].
  apply negb_true_iff in Hb. rewrite (IH Hu). unfold sub_byte. rewrite Hb. reflexivity.
Qed.

(** A line without CR or LF, ended by CRLF, is read as itself at every
    position and under every profile. *)
Lemma pline_clean p pos u z : forallb nb u = true -> pline p pos (u ++ CR :: LF :: z) = LOk u z.
Proof.
  intros H. unfold pline, Spec.line, next_line.
  replace (u ++ CR :: LF :: z) with ((u ++ [CR]) ++ LF :: z) by (rewrite <- app_assoc; reflexivity).
  rewrite split_lf_nolf.
  2: { apply Forall_app. split; [|constructor; [reflexivity|constructor]].
       apply Forall_forall. intros b Hb. pose proof (proj1 (forallb_forall _ _) H b Hb) as Hn.
       unfold nb in Hn. apply andb_true_iff in Hn as [_ Hn]. exact Hn. }
  unfold strip_cr. rewrite rev_app_distr. cbn [rev app].
  replace (byte_eqb CR CR) with true by reflexivity. rewrite rev_involutive. cbv beta iota.
  destruct (bare_cr p pos); [rewrite map_sub_nocr by exact H|]; reflexivity.
Qed.

(** ** Field lines

    A line the translator writes: a name of [name_byte_min] bytes (RFC
    9113 §8.2.1, at every validation level), ": ", a value with no CR or
    LF. *)
Definition nmin (n : bytes) : bool := negb (is_nil n) && forallb name_byte_min n.
Definition fline_ok (f : field) : bool := nmin (fst f) && forallb nb (snd f).

Definition fval (p : Profile) (pos : Pos) (f : field) : field :=
  (fst f, trim (fvalue p pos (SP :: snd f))).

Lemma flush_some_inv p pos n r o :
  flush p pos (Some (n, r)) = Some o -> o = [(n, trim (fvalue p pos r))].
Proof. unfold flush. destruct (matchb _ _); congruence. Qed.

Lemma field_name_nocolon : alpha_ok (fun b => negb (byte_eqb b COLON)) field_name = true.
Proof. vm_compute. reflexivity. Qed.

Lemma colon_split n r n' r' :
  Forall (fun b => byte_eqb b COLON = false) n ->
  Forall (fun b => negb (byte_eqb b COLON) = true) n' ->
  n' ++ COLON :: r' = n ++ COLON :: r -> n' = n /\ r' = r.
Proof.
  revert n. induction n' as [|a n' IH]; intros [|c n] Hn Hn' E; cbn [app] in E.
  - injection E as ->. auto.
  - injection E as <- _. inversion Hn as [|? ? Hc _]. discriminate Hc.
  - injection E as -> _. inversion Hn' as [|? ? Ha _]. discriminate Ha.
  - injection E as -> E. inversion Hn; inversion Hn'; subst.
    destruct (IH n) as [-> ->]; auto.
Qed.

Lemma nmin_facts n : nmin n = true ->
  (exists c n', n = c :: n' /\ is_sp_htab c = false) /\
  Forall (fun b => byte_eqb b COLON = false) n /\
  Forall (fun b => is_sp_htab b = false) n /\ forallb nb n = true /\ Bytes.lower n = n.
Proof.
  unfold nmin. intros H. apply andb_true_iff in H as [Hne H].
  assert (F : Forall (fun b => name_byte_min b = true) n) by (apply Forall_forall, forallb_forall; exact H).
  assert (G : forall b, name_byte_min b = true ->
    nb b = true /\ is_sp_htab b = false /\ byte_eqb b COLON = false /\ lower_byte b = b)
    by exact name_min_facts.
  split; [|split; [|split; [|split]]].
  - destruct n as [|c n']; [discriminate|]. exists c, n'. split; [reflexivity|].
    inversion F; subst. destruct (G c) as (_ & A & _); auto.
  - eapply Forall_impl; [|exact F]. intros b Hb. destruct (G b Hb) as (_ & _ & A & _). exact A.
  - eapply Forall_impl; [|exact F]. intros b Hb. destruct (G b Hb) as (_ & A & _). exact A.
  - apply forallb_forall. intros b Hb. destruct (G b (proj1 (Forall_forall _ _) F b Hb)) as (A & _). exact A.
  - unfold Bytes.lower. clear H Hne. induction F as [|b n Hb _ IH]; [reflexivity|]. cbn [map].
    rewrite IH. f_equal. destruct (G b Hb) as (_ & _ & _ & A). exact A.
Qed.

Lemma lf_clean_line f : fline_ok f = true ->
  forallb nb (fst f ++ COLON :: SP :: snd f) = true.
Proof.
  destruct f as [n v]. unfold fline_ok. cbn [fst snd]. intros H. apply andb_true_iff in H as [Hn Hv].
  destruct (nmin_facts n Hn) as (_ & _ & _ & Hb & _).
  apply forallb_app_iff. split; [exact Hb|]. cbn [forallb]. rewrite Hv. reflexivity.
Qed.

Lemma lf_shape f z : lf f ++ z = (fst f ++ COLON :: SP :: snd f) ++ CR :: LF :: z.
Proof. unfold lf, line, COLON_SP, H2Trans.CRLF. rewrite <- !app_assoc. reflexivity. Qed.

Lemma nil_app_cons {A} (a : list A) b c : [] = a ++ b :: c -> False.
Proof. destruct a; discriminate. Qed.

(** The field section is cut at the translator's lines, whatever the
    profile: the result is each field with its value trimmed, and the
    section ends exactly where the translator ended it. *)
Lemma fields_det p pos : forall F cur first z fs z',
  forallb fline_ok F = true ->
  Fields p pos cur first (flat_map lf F ++ CRLF_b ++ z) fs z' ->
  z' = z /\ exists o, flush p pos cur = Some o /\ fs = o ++ map (fval p pos) F.
Proof.
  induction F as [|f F IH]; intros cur first z fs z' Hok H.
  - cbn [flat_map app] in H. unfold CRLF_b in H. cbn [app] in H.
    assert (Hl : pline p pos (CR :: LF :: z) = LOk [] z) by exact (pline_clean p pos [] z eq_refl).
    remember (CR :: LF :: z) as x eqn:Ex. clear Hl. destruct H; subst x;
    match goal with Hp : pline _ _ (CR :: LF :: z) = _ |- _ =>
      rewrite (pline_clean p pos [] z eq_refl : pline p pos (CR :: LF :: z) = LOk [] z) in Hp end.
    + injection H as ->. split; [reflexivity|]. exists o. rewrite app_nil_r. auto.
    + injection H as E _. exact (False_ind _ (nil_app_cons _ _ _ E)).
    + injection H0 as E _. rewrite app_assoc in E. exact (False_ind _ (nil_app_cons _ _ _ E)).
    + injection H0 as E _. discriminate E.
    + injection H0 as E _. discriminate E.
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hf HF].
    cbn [flat_map] in H. rewrite <- app_assoc, lf_shape in H.
    set (rest := flat_map lf F ++ CRLF_b ++ z) in H.
    assert (Hl : pline p pos ((fst f ++ COLON :: SP :: snd f) ++ CR :: LF :: rest)
                 = LOk (fst f ++ COLON :: SP :: snd f) rest)
      by exact (pline_clean _ _ _ _ (lf_clean_line f Hf)).
    pose proof Hf as Hf'. unfold fline_ok in Hf'. apply andb_true_iff in Hf' as [Hn _].
    destruct (nmin_facts _ Hn) as ((c & n' & En & Hc) & Hcol & Hws & _ & _).
    remember ((fst f ++ COLON :: SP :: snd f) ++ CR :: LF :: rest) as x eqn:Ex.
    clear Hl. destruct H; subst x;
    match goal with Hp : pline _ _ ((fst f ++ COLON :: SP :: snd f) ++ CR :: LF :: rest) = _ |- _ =>
      rewrite (pline_clean _ _ _ _ (lf_clean_line f Hf)) in Hp end.
    + injection H as E _. try symmetry in E. exact (False_ind _ (nil_app_cons _ _ _ E)).
    + injection H as E <-. symmetry in E.
      destruct (colon_split _ _ _ _ Hcol (alpha_ok_sound _ _ _ field_name_nocolon H0) E) as [-> ->].
      destruct (IH _ _ _ _ _ HF H2) as (-> & o' & Ho' & ->).
      apply flush_some_inv in Ho'. subst o'.
      split; [reflexivity|]. exists o. split; [exact H1|].
      destruct f. reflexivity.
    + exfalso. injection H0 as E _.
      assert (Hnw : Forall (fun b => negb (byte_eqb b COLON) = true) (n ++ w)).
      { apply Forall_app. split; [exact (alpha_ok_sound _ _ _ field_name_nocolon H1)|].
        apply Forall_forall. intros b Hb. pose proof (proj1 (forallb_forall _ _) H3 b Hb) as Hs.
        unfold is_sp_htab in Hs. apply orb_true_iff in Hs as [Hs|Hs]; apply byte_eqb_eq in Hs; subst; reflexivity. }
      symmetry in E. rewrite app_assoc in E. destruct (colon_split _ _ _ _ Hcol Hnw E) as [Ew _].
      destruct w as [|a w]; [contradiction|].
      assert (Ha : In a (fst f)) by (rewrite <- Ew; apply in_or_app; right; left; reflexivity).
      pose proof (proj1 (Forall_forall _ _) Hws a Ha) as Hna.
      cbn [forallb] in H3. rewrite Hna in H3. discriminate H3.
    + exfalso. injection H0 as E _. rewrite En in E. injection E as -> _. congruence.
    + exfalso. injection H0 as E _. rewrite En in E. injection E as -> _. congruence.
Qed.

(** The head: the request line is the translator's first line, the
    fields its field lines, and the head ends where the translator ended
    it. *)
Lemma head_det p L F z rl fs x1 :
  forallb nb L = true -> L <> [] -> forallb fline_ok F = true ->
  Head p (L ++ CR :: LF :: (flat_map lf F ++ CRLF_b ++ z)) rl fs x1 ->
  x1 = z /\ ReqLine p L rl /\ fs = map (fval p PFields) F.
Proof.
  intros HL Hne HF H.
  assert (Hl : pline p PStart (L ++ CR :: LF :: (flat_map lf F ++ CRLF_b ++ z))
               = LOk L (flat_map lf F ++ CRLF_b ++ z)) by exact (pline_clean _ _ _ _ HL).
  remember (L ++ CR :: LF :: (flat_map lf F ++ CRLF_b ++ z)) as x eqn:Ex.
  clear Hl. destruct H; subst x;
  match goal with Hp : pline _ _ (L ++ CR :: LF :: (flat_map lf F ++ CRLF_b ++ z)) = _ |- _ =>
    rewrite (pline_clean _ _ _ _ HL) in Hp end.
  - injection H0 as E _. contradiction.
  - injection H as <- <-.
    destruct (fields_det _ _ _ _ _ _ _ _ HF H1) as (-> & o & Ho & ->).
    cbn in Ho. injection Ho as <-. auto.
Qed.

(** ** What the translator writes *)

Lemma accept_guards p fs data tr q : accept p fs data tr = Some q ->
  field_checks p (q_fields q) = true /\ field_checks p (q_trailers q) = true
  /\ pseudo_checks (mp_pseudo p) q = true.
Proof.
  unfold accept. destruct (project fs data tr) as [q0|]; [|discriminate].
  destruct (guards p q0 data) eqn:G; [|discriminate]. intros E. injection E as <-.
  unfold guards in G. rewrite !andb_true_iff in G. tauto.
Qed.

Lemma name_ok_nmin l n : name_ok l n = true -> nmin n = true.
Proof.
  unfold name_ok, nmin. intros H. apply andb_true_iff in H as [Hl H].
  apply andb_true_iff. split; [destruct n; [discriminate|reflexivity]|].
  destruct l; [exact H|exact (forallb_impl _ _ _ name_byte_full_min H)].
Qed.

Lemma value_ok_nb l v : value_ok l v = true -> forallb nb v = true.
Proof.
  unfold value_ok. intros H. apply andb_true_iff in H as [_ H].
  destruct l; [exact (forallb_impl _ _ _ value_min_nb H)|].
  apply (forallb_impl _ _ _ value_min_nb). exact (forallb_impl _ _ _ value_byte_full_min H).
Qed.

(** A field the HTTP/2 front end accepted is a clean line and is not
    Transfer-Encoding. *)
Definition te_free (f : field) : bool := negb (bytes_eqb (Bytes.lower (fst f)) s_transfer_encoding).

Lemma field_checks_clean p fs : field_checks p fs = true ->
  forallb fline_ok fs = true /\ forallb te_free fs = true.
Proof.
  unfold field_checks. induction fs as [|[n v] fs IH]; [auto|]. cbn [forallb fst snd].
  intros H. apply andb_true_iff in H as [Hf Hfs]. destruct (IH Hfs) as [A B].
  rewrite !andb_true_iff in Hf. destruct Hf as [[Hn Hv] Ha].
  apply name_ok_nmin in Hn. rewrite A, B, !andb_true_r. split.
  - unfold fline_ok. cbn [fst snd]. rewrite Hn. exact (value_ok_nb _ _ Hv).
  - unfold te_free. cbn [fst]. destruct (nmin_facts n Hn) as (_ & _ & _ & _ & ->).
    unfold field_allowed, conn_specific in Ha. cbn [fst snd] in Ha.
    apply andb_true_iff in Ha as [Ha _]. apply negb_true_iff in Ha. rewrite !orb_false_iff in Ha.
    destruct Ha as [[[[_ _] _] Ht] _].
    change (H2Msg.lower [x54; x72; x61; x6e; x73; x66; x65; x72; x2d;
                         x45; x6e; x63; x6f; x64; x69; x6e; x67]) with s_transfer_encoding in Ht.
    rewrite Ht. reflexivity.
Qed.

Lemma pseudo_value_nb l k v : pseudo_value_ok l k v = true -> forallb nb v = true.
Proof.
  intros H. apply (pseudo_value_ok_le PlFieldValue l k v) in H; [|destruct l; reflexivity].
  exact (value_ok_nb VMinimal v H).
Qed.

Lemma pseudo_checks_nb l q : pseudo_checks l q = true ->
  forallb nb (q_method q) = true /\ forallb nb (q_scheme q) = true /\ forallb nb (q_path q) = true
  /\ match q_authority q with Some a => forallb nb a = true | None => True end.
Proof.
  unfold pseudo_checks. intros H. rewrite !andb_true_iff in H. destruct H as [[[Hm Hs] Hp] Ha].
  split; [exact (pseudo_value_nb _ _ _ Hm)|]. split; [exact (pseudo_value_nb _ _ _ Hs)|].
  split; [exact (pseudo_value_nb _ _ _ Hp)|].
  destruct (q_authority q); [exact (pseudo_value_nb _ _ _ Ha)|exact I].
Qed.

Lemma reencode_nb r u : forallb nb u = true -> forallb nb (reencode r u) = true.
Proof.
  destruct r; [exact (fun H => H)|]. cbn [reencode]. intros _.
  induction u as [|b u IH]; [reflexivity|]. cbn [flat_map]. apply forallb_app_iff. split; [|exact IH].
  destruct (in_range 33 126 b && negb (byte_eqb b SP)) eqn:E; [|apply pct_nb].
  cbn [forallb]. rewrite andb_true_r. destruct b; try reflexivity; discriminate E.
Qed.

Lemma target_nb t q :
  forallb nb (q_scheme q) = true -> forallb nb (q_path q) = true ->
  match q_authority q with Some a => forallb nb a = true | None => True end ->
  forallb nb (target t q) = true.
Proof.
  intros Hs Hp Ha. unfold target. pose proof (reencode_nb (tp_path t) _ Hp) as Hr.
  destruct (tp_target t); [exact Hr|]. destruct (q_authority q) as [a|]; [|exact Hr].
  rewrite !forallb_app_iff. repeat split; auto.
Qed.

Lemma digits_eq f : forall n, H2Trans.digits f n = H1Ser.digits f n.
Proof. induction f as [|f IH]; intros n; [reflexivity|]. cbn [H2Trans.digits H1Ser.digits]. rewrite IH. reflexivity. Qed.

Lemma h2dec_is_dec n : H2Trans.dec n = H1Ser.dec n.
Proof. apply digits_eq. Qed.

Lemma content_length_clean :
  alpha_ok (fun b => nb b && negb (byte_eqb b x00) && not_sp_htab b && negb (byte_eqb b COMMA)) content_length = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dec_facts n :
  H2Trans.dec n <> [] /\
  Forall (fun b => nb b && negb (byte_eqb b x00) && not_sp_htab b && negb (byte_eqb b COMMA) = true) (H2Trans.dec n)
  /\ decimal_value (H2Trans.dec n) = n.
Proof.
  rewrite h2dec_is_dec. destruct (dec_ok n) as [Hm Hv].
  split; [|split; [exact (alpha_ok_sound _ _ _ content_length_clean Hm)|exact Hv]].
  destruct (plus_charclass DIGIT _ eq_refl Hm) as [Hne _]. exact Hne.
Qed.

Lemma forwarded_sub P t q : forallb P (q_fields q) = true -> forallb P (forwarded_fields t q) = true.
Proof.
  intros H. unfold forwarded_fields, drop_name. cbv zeta.
  destruct (tp_te t); repeat apply forallb_filter; exact H.
Qed.

Lemma merged_sub P t q : forallb P (q_trailers q) = true -> forallb P (merged_fields t q) = true.
Proof. intros H. unfold merged_fields. destruct (tp_trailers t); [reflexivity|reflexivity|exact H]. Qed.

Lemma forallb_nb_of_Forall P u :
  Forall (fun b => P b = true) u -> (forall b, P b = true -> nb b = true) -> forallb nb u = true.
Proof.
  intros F H. apply forallb_forall. intros b Hb. apply H. exact (proj1 (Forall_forall _ _) F b Hb).
Qed.

(** Every line the translator writes is clean and none is
    Transfer-Encoding, whatever the front end accepted. *)
Lemma h1_fields_clean p fs0 data tr q t : accept p fs0 data tr = Some q ->
  forallb fline_ok (h1_fields t q) = true /\ forallb te_free (h1_fields t q) = true.
Proof.
  intros Ha. destruct (accept_guards _ _ _ _ _ Ha) as (Hf & Ht & Hp).
  destruct (field_checks_clean _ _ Hf) as [Hf1 Hf2]. destruct (field_checks_clean _ _ Ht) as [Ht1 Ht2].
  destruct (pseudo_checks_nb _ _ Hp) as (_ & _ & _ & Ha').
  destruct (dec_facts (length (q_body q))) as (_ & Hd & _).
  assert (Hdn : forallb nb (H2Trans.dec (length (q_body q))) = true).
  { apply (forallb_nb_of_Forall _ _ Hd). intros b Hb. rewrite !andb_true_iff in Hb. tauto. }
  assert (Hh : forallb fline_ok (host_fields_of q) = true /\ forallb te_free (host_fields_of q) = true).
  { unfold host_fields_of. destruct (q_authority q) as [a|]; [|auto].
    cbn [forallb]. unfold fline_ok. cbn [fst snd]. rewrite Ha'. auto. }
  assert (Hc : forallb fline_ok (conn_fields t) = true /\ forallb te_free (conn_fields t) = true).
  { unfold conn_fields. destruct (tp_conn t); split; reflexivity. }
  assert (Hl : forallb fline_ok [(s_cl, H2Trans.dec (length (q_body q)))] = true /\
               forallb te_free [(s_cl, H2Trans.dec (length (q_body q)))] = true).
  { cbn [forallb]. unfold fline_ok. cbn [fst snd]. rewrite Hdn. split; reflexivity. }
  unfold h1_fields. split; repeat (apply forallb_app_iff; split); try tauto;
    first [apply forwarded_sub | apply merged_sub]; assumption.
Qed.

(** ** The boundary *)

Lemma field_values_fval p pos nm F :
  field_values nm (map (fval p pos) F)
  = map (fun f => trim (fvalue p pos (SP :: snd f))) (filter (fun f => bytes_eqb (Bytes.lower (fst f)) nm) F).
Proof.
  unfold field_values. induction F as [|f F IH]; [reflexivity|].
  cbn [map filter]. unfold fval at 1. cbn [fst snd].
  destruct (bytes_eqb (Bytes.lower (fst f)) nm); cbn [map]; rewrite IH; reflexivity.
Qed.

Lemma filter_te_free F : forallb te_free F = true ->
  filter (fun f => bytes_eqb (Bytes.lower (fst f)) s_transfer_encoding) F = [].
Proof.
  induction F as [|f F IH]; [reflexivity|]. cbn [forallb filter]. intros H.
  apply andb_true_iff in H as [Hf HF]. unfold te_free in Hf. apply negb_true_iff in Hf.
  rewrite Hf. exact (IH HF).
Qed.

Lemma split_on_nosep sep u : forallb (fun b => negb (byte_eqb b sep)) u = true -> split_on sep u = [u].
Proof.
  induction u as [|b u IH]; [reflexivity|]. cbn [forallb split_on]. intros H.
  apply andb_true_iff in H as [Hb Hu]. apply negb_true_iff in Hb. rewrite Hb, (IH Hu). reflexivity.
Qed.

Lemma trim_nows u : Forall (fun b => not_sp_htab b = true) u -> trim u = u.
Proof.
  intros H. unfold trim, rtrim. rewrite (ltrim_nows u H).
  rewrite (ltrim_nows (rev u)) by (apply Forall_rev; exact H). apply rev_involutive.
Qed.

Lemma map_sub_nonul u : Forall (fun b => byte_eqb b x00 = false) u -> map (sub_byte x00 SP) u = u.
Proof.
  induction 1 as [|b u Hb _ IH]; [reflexivity|]. cbn [map]. rewrite IH. unfold sub_byte. rewrite Hb. reflexivity.
Qed.

Lemma dec_value_read p n : trim (fvalue p PFields (SP :: H2Trans.dec n)) = H2Trans.dec n.
Proof.
  destruct (dec_facts n) as (_ & F & _).
  assert (Hz : Forall (fun b => byte_eqb b x00 = false) (SP :: H2Trans.dec n)).
  { constructor; [reflexivity|]. eapply Forall_impl; [|exact F]. intros b Hb.
    rewrite !andb_true_iff in Hb. destruct Hb as [[[_ Hb] _] _]. apply negb_true_iff in Hb. exact Hb. }
  unfold fvalue. destruct (nul_sp p PFields); [rewrite (map_sub_nonul _ Hz)|];
  change (trim (SP :: H2Trans.dec n)) with (trim (H2Trans.dec n));
  apply trim_nows; eapply Forall_impl; try exact F; intros b Hb; rewrite !andb_true_iff in Hb; tauto.
Qed.

Lemma in_cl_elems v vals : In v vals -> v <> [] ->
  forallb (fun b => negb (byte_eqb b COMMA)) v = true -> trim v = v -> In v (cl_elems vals).
Proof.
  intros Hin Hne Hc Ht. unfold cl_elems, cl_pieces. apply filter_In. split.
  - apply in_map_iff. exists v. split; [exact Ht|]. apply in_flat_map. exists v. split; [exact Hin|].
    rewrite (split_on_nosep _ _ Hc). left. reflexivity.
  - destruct v; [contradiction|reflexivity].
Qed.

Lemma app_len_inv {A} (a b c d : list A) : a ++ b = c ++ d -> length a = length c -> a = c /\ b = d.
Proof.
  revert c. induction a as [|x a IH]; intros [|y c] E L; try discriminate L; [auto|].
  cbn [app] in E. injection E as -> E. cbn [length] in L. injection L as L.
  destruct (IH c E L) as [-> ->]. auto.
Qed.

Definition rline (t : tprofile) (q : h2req) : bytes := q_method q ++ SP :: target t q ++ SP :: s_HTTP11.

Lemma ser_shape t q y :
  ser_sp (h1_req t q) ++ y = rline t q ++ CR :: LF :: (flat_map lf (h1_fields t q) ++ CRLF_b ++ (q_body q ++ y)).
Proof.
  unfold ser_sp, h1_req, rline. cbn [req_method req_target req_fields req_body].
  unfold CRLF_b. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity.
Qed.

Lemma rline_clean p fs0 data tr q t : accept p fs0 data tr = Some q ->
  forallb nb (rline t q) = true /\ rline t q <> [].
Proof.
  intros Ha. destruct (accept_guards _ _ _ _ _ Ha) as (_ & _ & Hp).
  destruct (pseudo_checks_nb _ _ Hp) as (Hm & Hs & Hpa & Hau).
  split; [|unfold rline; destruct (q_method q); discriminate].
  unfold rline. rewrite forallb_app. rewrite Hm. cbn [forallb andb].
  rewrite forallb_app, (target_nb t q Hs Hpa Hau). reflexivity.
Qed.

(** What any back end does with the unchecked rendering, as long as it
    does not read a CONNECT: either no request at all, or exactly the
    translated content and a stop exactly at the end of the rendering. *)
Theorem unchecked_req p t b fs0 data tr q y r rest c :
  tp_body t = BfClFromData -> accept p fs0 data tr = Some q ->
  Req b (serialize t q ++ y) r rest c ->
  ReqLine b (rline t q) (req_method r, req_target r, req_version r) /\
  req_fields r = map (fval b PFields) (h1_fields t q) /\
  (bytes_eqb (req_method r) s_CONNECT = false -> rest = y /\ req_body r = q_body q).
Proof.
  intros Hb Ha E. rewrite (serialize_from_data t q Hb), ser_shape in E.
  destruct (h1_fields_clean p fs0 data tr q t Ha) as [HF HT].
  destruct (rline_clean p fs0 data tr q t Ha) as [HL HLne].
  remember (rline t q ++ CR :: LF :: (flat_map lf (h1_fields t q) ++ CRLF_b ++ (q_body q ++ y))) as x eqn:Ex.
  destruct E as [x m tg maj minor fs1 x1 body tr1 x' forced close Hh Hmaj Htg Hho Hcon Hrb Hcl].
  subst x. destruct (head_det _ _ _ _ _ _ _ HL HLne HF Hh) as (-> & Hrl & ->).
  cbn [req_method req_target req_version req_fields req_body]. split; [exact Hrl|]. split; [reflexivity|].
  intros Hcn. unfold ReqBody in Hrb. rewrite Hcn in Hrb.
  set (F := h1_fields t q) in *.
  assert (Hte : field_values s_transfer_encoding (map (fval b PFields) F) = []).
  { rewrite field_values_fval, (filter_te_free F HT). reflexivity. }
  destruct (dec_facts (length (q_body q))) as (Hdne & Hd & Hdv).
  assert (Hin : In (H2Trans.dec (length (q_body q)))
                   (cl_elems (field_values s_content_length (map (fval b PFields) F)))).
  { apply in_cl_elems.
    - rewrite field_values_fval. apply in_map_iff. exists (s_cl, H2Trans.dec (length (q_body q))).
      cbn [snd]. split; [apply dec_value_read|]. apply filter_In. split; [|reflexivity].
      unfold F, h1_fields. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
      left. reflexivity.
    - exact Hdne.
    - apply forallb_forall. intros b0 Hb0. pose proof (proj1 (Forall_forall _ _) Hd b0 Hb0) as H0.
      rewrite !andb_true_iff in H0. tauto.
    - apply trim_nows. eapply Forall_impl; [|exact Hd]. intros b0 H0. rewrite !andb_true_iff in H0. tauto. }
  remember (q_body q ++ y) as xb eqn:Exb.
  destruct Hrb as [x0 body0 tr0 x0' Hte'| x0 n body0 x0' _ _ _ Hn _ Ex Hlen | x0 _ Hcl'].
  - exfalso. apply Hte'. exact Hte.
  - pose proof (proj1 (Forall_forall _ _) Hn _ Hin) as Hv. cbv beta in Hv. rewrite Hdv in Hv.
    rewrite <- Hv in Hlen. rewrite Exb in Ex.
    destruct (app_len_inv _ _ _ _ Ex (eq_sym Hlen)) as [-> ->]. auto.
  - exfalso. rewrite Hcl' in Hin. exact Hin.
Qed.

Theorem unchecked_boundary p t b fs0 data tr q y r rest c :
  tp_body t = BfClFromData -> accept p fs0 data tr = Some q ->
  spec b (serialize t q ++ y) = OAccept r rest c ->
  bytes_eqb (req_method r) s_CONNECT = false ->
  rest = y /\ req_body r = q_body q.
Proof.
  intros Hb Ha E. apply spec_accept in E.
  destruct (unchecked_req p t b fs0 data tr q y r rest c Hb Ha E) as (_ & _ & H). exact H.
Qed.

(** ** Which method the back end reads *)

(** *** A back end that parses the request line strictly *)

Fixpoint nsp (u : bytes) : nat :=
  match u with [] => 0 | b :: u' => (if byte_eqb b SP then 1 else 0) + nsp u' end.

Lemma nsp_app a b : nsp (a ++ b) = nsp a + nsp b.
Proof. induction a as [|c a IH]; [reflexivity|]. cbn [app nsp]. rewrite IH. lia. Qed.

Lemma nsp_zero u : Forall (fun b => negb (byte_eqb b SP) = true) u -> nsp u = 0.
Proof. induction 1 as [|b u Hb _ IH]; [reflexivity|]. cbn [nsp]. apply negb_true_iff in Hb. rewrite Hb, IH. reflexivity. Qed.

Lemma nsp_zero_inv u : nsp u = 0 -> Forall (fun b => byte_eqb b SP = false) u.
Proof.
  induction u as [|b u IH]; [constructor|]. cbn [nsp]. destruct (byte_eqb b SP) eqn:E; [discriminate|].
  intros H. constructor; [exact E|exact (IH H)].
Qed.

Lemma sp_split n r n' r' :
  Forall (fun b => byte_eqb b SP = false) n ->
  Forall (fun b => negb (byte_eqb b SP) = true) n' ->
  n' ++ SP :: r' = n ++ SP :: r -> n' = n.
Proof.
  revert n. induction n' as [|a n' IH]; intros [|c n] Hn Hn' E; cbn [app] in E.
  - reflexivity.
  - injection E as <- _. inversion Hn as [|? ? Hc _]. discriminate Hc.
  - injection E as -> _. inversion Hn' as [|? ? Ha _]. discriminate Ha.
  - injection E as -> E. inversion Hn; inversion Hn'; subst. f_equal. apply (IH n); auto.
Qed.

Lemma method_nosp : alpha_ok (fun b => negb (byte_eqb b SP)) method_r = true.
Proof. vm_compute. reflexivity. Qed.
Lemma target_nosp : alpha_ok (fun b => negb (byte_eqb b SP)) request_target = true.
Proof. vm_compute. reflexivity. Qed.
Lemma version_nosp : alpha_ok (fun b => negb (byte_eqb b SP)) HTTP_version = true.
Proof. vm_compute. reflexivity. Qed.

(** A back end that does not take [lenient_request_line] reads the
    request line only as [method SP target SP version]; the rendering has
    two SPs outside the method and target, so the method has none and is
    read whole. *)
Theorem rl_strict_method p t b fs0 data tr q m tg v :
  lenient_request_line b = false -> accept p fs0 data tr = Some q ->
  ReqLine b (rline t q) (m, tg, v) -> m = q_method q.
Proof.
  intros Hl Ha H. inversion H as [m' t' v' Hm Ht Hv E | ]; subst.
  - pose proof (alpha_ok_sound _ _ _ method_nosp Hm) as Fm.
    pose proof (alpha_ok_sound _ _ _ target_nosp Ht) as Ft.
    pose proof (alpha_ok_sound _ _ _ version_nosp Hv) as Fv.
    assert (Hc : nsp (rline t q) = 2).
    { rewrite <- E. rewrite nsp_app. cbn [nsp]. rewrite nsp_app. cbn [nsp].
      rewrite (nsp_zero _ Fm), (nsp_zero _ Ft), (nsp_zero _ Fv). reflexivity. }
    unfold rline in Hc. rewrite nsp_app in Hc. cbn [nsp] in Hc. rewrite nsp_app in Hc. cbn [nsp] in Hc.
    replace (nsp s_HTTP11) with 0 in Hc by reflexivity.
    assert (Hq : nsp (q_method q) = 0) by (replace (byte_eqb SP SP) with true in Hc by reflexivity; lia).
    unfold rline in E.
    exact (sp_split _ _ _ _ (nsp_zero_inv _ Hq) Fm E).
  - congruence.
Qed.

(** *** A front end that checks pseudo-header values by byte class *)

Definition isw (b : byte) : bool := is_lenient_ws b.
Definition nws (u : bytes) : bool := forallb (fun b => negb (isw b)) u.

Fixpoint wsplit (u : bytes) : bytes * list bytes :=
  match u with
  | [] => ([], [])
  | b :: u' =>
      let (c, ws) := wsplit u' in
      if isw b then ([], if is_nil c then ws else c :: ws) else (b :: c, ws)
  end.

(** The whitespace-separated words of a line. *)
Definition words (u : bytes) : list bytes :=
  let (c, ws) := wsplit u in if is_nil c then ws else c :: ws.

Lemma wsplit_nws a u : nws a = true -> wsplit (a ++ u) = (a ++ fst (wsplit u), snd (wsplit u)).
Proof.
  induction a as [|b a IH]; intros H; [cbn [app]; destruct (wsplit u); reflexivity|].
  cbn [nws forallb] in H. apply andb_true_iff in H as [Hb Ha]. apply negb_true_iff in Hb.
  cbn [app wsplit]. rewrite (IH Ha). rewrite Hb. reflexivity.
Qed.

Lemma wsplit_ws w u : isw w = true -> wsplit (w :: u) = ([], words u).
Proof. intros H. cbn [wsplit]. unfold words. destruct (wsplit u). rewrite H. reflexivity. Qed.

Lemma words_ws_app w u : forallb isw w = true -> words (w ++ u) = words u.
Proof.
  induction w as [|a w IH]; intros H; [reflexivity|]. cbn [forallb] in H. apply andb_true_iff in H as [Ha Hw].
  cbn [app]. unfold words at 1. rewrite (wsplit_ws _ _ Ha). exact (IH Hw).
Qed.

Lemma words_opt a w u : nws a = true -> isw w = true ->
  words (a ++ w :: u) = (if is_nil a then [] else [a]) ++ words u.
Proof.
  intros Ha Hw. unfold words at 1. rewrite (wsplit_nws _ _ Ha), (wsplit_ws _ _ Hw).
  cbn [fst snd]. rewrite app_nil_r. destruct a; reflexivity.
Qed.

Lemma words_single a : nws a = true -> words a = if is_nil a then [] else [a].
Proof.
  intros Ha. unfold words. rewrite <- (app_nil_r a) at 1. rewrite (wsplit_nws _ _ Ha).
  cbn [fst snd wsplit]. rewrite app_nil_r. destruct a; reflexivity.
Qed.

Lemma isw_SP : isw SP = true.
Proof. reflexivity. Qed.

Lemma lenient_ws_charclass : charclass lenient_ws = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ws_forallb w : matches (RStar lenient_ws) w -> forallb isw w = true.
Proof.
  intros H. apply forallb_forall. intros b Hb.
  exact (proj1 (Forall_forall _ _) (star_charclass _ _ lenient_ws_charclass H) b Hb).
Qed.

Lemma ws_plus w : matches (RPlus lenient_ws) w -> exists a w', w = a :: w' /\ isw a = true /\ forallb isw w' = true.
Proof.
  intros H. destruct (plus_charclass _ _ lenient_ws_charclass H) as [Hne F].
  destruct w as [|a w']; [contradiction|]. inversion F; subst. exists a, w'. split; [reflexivity|].
  split; [exact H2|]. apply forallb_forall. intros b Hb. exact (proj1 (Forall_forall _ _) H3 b Hb).
Qed.

Lemma method_nws : alpha_ok (fun b => negb (isw b)) method_r = true. Proof. vm_compute. reflexivity. Qed.
Lemma target_nws : alpha_ok (fun b => negb (isw b)) request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma version_nws : alpha_ok (fun b => negb (isw b)) HTTP_version = true. Proof. vm_compute. reflexivity. Qed.
Lemma method_nn : nullable method_r = false. Proof. vm_compute. reflexivity. Qed.
Lemma target_nn : nullable request_target = false. Proof. vm_compute. reflexivity. Qed.
Lemma version_nn : nullable HTTP_version = false. Proof. vm_compute. reflexivity. Qed.

Lemma word_of r u : alpha_ok (fun b => negb (isw b)) r = true -> nullable r = false -> matches r u ->
  nws u = true /\ is_nil u = false.
Proof.
  intros Ha Hn H. split.
  - apply forallb_forall. intros b Hb. exact (proj1 (Forall_forall _ _) (alpha_ok_sound _ _ _ Ha H) b Hb).
  - destruct u; [|reflexivity]. apply nullable_complete in H. congruence.
Qed.

(** A request line the back end accepts has exactly three words: the
    method, the target and the version. *)
Lemma reqline_words p L m t v : ReqLine p L (m, t, v) -> exists vb, words L = [m; t; vb].
Proof.
  intros H. inversion H as [m' t' v' Hm Ht Hv E | w0 m' w1 t' w2 v' w3 _ H0 H1 H2 H3 Hm Ht Hv E]; subst.
  - destruct (word_of _ _ method_nws method_nn Hm) as [Am Bm].
    destruct (word_of _ _ target_nws target_nn Ht) as [At Bt].
    destruct (word_of _ _ version_nws version_nn Hv) as [Av Bv].
    exists v'. rewrite (words_opt _ _ _ Am isw_SP), (words_opt _ _ _ At isw_SP), (words_single _ Av).
    rewrite Bm, Bt, Bv. reflexivity.
  - destruct (word_of _ _ method_nws method_nn Hm) as [Am Bm].
    destruct (word_of _ _ target_nws target_nn Ht) as [At Bt].
    destruct (word_of _ _ version_nws version_nn Hv) as [Av Bv].
    destruct (ws_plus _ H1) as (a1 & w1' & -> & Ha1 & Hw1).
    destruct (ws_plus _ H2) as (a2 & w2' & -> & Ha2 & Hw2).
    exists v'. rewrite (words_ws_app _ _ (ws_forallb _ H0)).
    cbn [app]. rewrite (words_opt _ _ _ Am Ha1), (words_ws_app _ _ Hw1).
    rewrite (words_opt _ _ _ At Ha2), (words_ws_app _ _ Hw2).
    rewrite Bm, Bt. cbn [app].
    destruct w3 as [|a3 w3'].
    + rewrite app_nil_r, (words_single _ Av), Bv. reflexivity.
    + pose proof (ws_forallb _ H3) as Hw3. cbn [forallb] in Hw3. apply andb_true_iff in Hw3 as [Ha3 Hw3].
      rewrite (words_opt _ _ _ Av Ha3). rewrite <- (app_nil_r w3'). rewrite (words_ws_app _ _ Hw3), Bv.
      reflexivity.
Qed.

Lemma class_nws b : pseudo_byte_class b = true -> negb (isw b) = true.
Proof. destruct b; reflexivity || discriminate. Qed.

Lemma pct_nws b : nws (pct b) = true.
Proof. destruct b; reflexivity. Qed.

Lemma pseudo_class_nws l k v : l <> PlFieldValue -> pseudo_value_ok l k v = true -> nws v = true.
Proof.
  intros Hl H. unfold nws. apply (forallb_impl _ _ _ class_nws).
  destruct l; [contradiction|exact H|exact (syntax_class _ _ H)].
Qed.

Lemma reencode_nws r u : nws u = true -> nws (reencode r u) = true.
Proof.
  destruct r; [exact (fun H => H)|]. cbn [reencode]. intros _. unfold nws.
  induction u as [|b u IH]; [reflexivity|]. cbn [flat_map]. apply forallb_app_iff. split; [|exact IH].
  destruct (in_range 33 126 b && negb (byte_eqb b SP)) eqn:E; [|apply pct_nws].
  cbn [forallb]. rewrite andb_true_r. destruct b; try reflexivity; discriminate E.
Qed.

Lemma target_nws_q l t q : l <> PlFieldValue -> pseudo_checks l q = true -> nws (target t q) = true.
Proof.
  intros Hl H. unfold pseudo_checks in H. rewrite !andb_true_iff in H. destruct H as [[[_ Hs] Hp] Ha].
  pose proof (reencode_nws (tp_path t) _ (pseudo_class_nws _ _ _ Hl Hp)) as Hr.
  unfold target. destruct (tp_target t); [exact Hr|]. destruct (q_authority q) as [a|]; [|exact Hr].
  unfold nws in *. rewrite !forallb_app_iff. repeat split; auto.
  - exact (pseudo_class_nws _ _ _ Hl Hs).
  - exact (pseudo_class_nws _ _ _ Hl Ha).
Qed.

(** A front end at [PlByteClass] or [PlSyntax] accepts no whitespace in
    [:method], [:scheme], [:authority] or [:path], so the rendering's
    request line has at most three words, the method first; a back end
    that accepts the line (strictly or on whitespace) reads that method. *)
Theorem rl_class_method p t b fs0 data tr q m tg v :
  mp_pseudo p <> PlFieldValue -> accept p fs0 data tr = Some q ->
  ReqLine b (rline t q) (m, tg, v) -> m = q_method q.
Proof.
  intros Hl Ha H. destruct (accept_guards _ _ _ _ _ Ha) as (_ & _ & Hp).
  pose proof Hp as Hp'. unfold pseudo_checks in Hp'. rewrite !andb_true_iff in Hp'.
  destruct Hp' as [[[Hm _] _] _].
  pose proof (pseudo_class_nws _ _ _ Hl Hm) as Am. pose proof (target_nws_q _ t q Hl Hp) as At.
  destruct (reqline_words _ _ _ _ _ H) as (vb & Hw).
  unfold rline in Hw. rewrite (words_opt _ _ _ Am isw_SP), (words_opt _ _ _ At isw_SP) in Hw.
  rewrite (words_single s_HTTP11 eq_refl) in Hw. cbn [is_nil s_HTTP11] in Hw.
  destruct (q_method q) as [|c qm] eqn:Eq; cbn [is_nil app] in Hw.
  - destruct (target t q); cbn [is_nil app] in Hw; discriminate Hw.
  - injection Hw as <- _. reflexivity.
Qed.

(** ** No re-split *)

Theorem unchecked_method p t b fs0 data tr q y r rest c :
  tp_body t = BfClFromData -> accept p fs0 data tr = Some q ->
  (lenient_request_line b = false \/ mp_pseudo p <> PlFieldValue) ->
  spec b (serialize t q ++ y) = OAccept r rest c -> req_method r = q_method q.
Proof.
  intros Hb Ha Hc E. apply spec_accept in E.
  destruct (unchecked_req p t b fs0 data tr q y r rest c Hb Ha E) as (Hrl & _ & _).
  destruct Hc as [Hc|Hc]; [exact (rl_strict_method _ _ _ _ _ _ _ _ _ _ Hc Ha Hrl)|].
  exact (rl_class_method _ _ _ _ _ _ _ _ _ _ Hc Ha Hrl).
Qed.

(** The positive statement for the unchecked translator: whenever the
    back end parses request lines strictly, or the front end checks
    pseudo-header values at least by byte class, a message whose
    [:method] is not CONNECT is either refused by the back end or read
    with the translated content and the translated boundary -- never cut
    elsewhere.  No [h1_ok] is assumed. *)
Theorem unchecked_no_resplit p t b fs0 data tr q y r rest c :
  tp_body t = BfClFromData -> accept p fs0 data tr = Some q ->
  (lenient_request_line b = false \/ mp_pseudo p <> PlFieldValue) ->
  bytes_eqb (q_method q) s_CONNECT = false ->
  spec b (serialize t q ++ y) = OAccept r rest c ->
  rest = y /\ req_body r = q_body q /\ req_method r = q_method q.
Proof.
  intros Hb Ha Hc Hm E. pose proof (unchecked_method p t b fs0 data tr q y r rest c Hb Ha Hc E) as Hr.
  rewrite <- Hr in Hm. destruct (unchecked_boundary p t b fs0 data tr q y r rest c Hb Ha E Hm) as [A B].
  auto.
Qed.

(** On a whole back-end stream: the first request the back end takes
    from the unchecked rendering of a non-CONNECT message ends where the
    rendering ends, so anything after it is the front end's next write. *)
Corollary unchecked_first_request p t b fs0 data tr q y :
  tp_body t = BfClFromData -> accept p fs0 data tr = Some q ->
  (lenient_request_line b = false \/ mp_pseudo p <> PlFieldValue) ->
  bytes_eqb (q_method q) s_CONNECT = false ->
  match spec b (serialize t q ++ y) with
  | OAccept r rest _ => rest = y /\ req_body r = q_body q
  | _ => True
  end.
Proof.
  intros Hb Ha Hc Hm. destruct (spec b (serialize t q ++ y)) as [r rest c| |] eqn:E; try exact I.
  destruct (unchecked_no_resplit p t b fs0 data tr q y r rest c Hb Ha Hc Hm E) as (A & B & _). auto.
Qed.

(** ** The exception, computed

    What the back end sees after the head of a CONNECT is not content.
    [Stream] reads it as the next request (a real server would open a
    tunnel and relay it to the CONNECT target; either way, the bytes the
    front end sent as this stream's DATA no longer belong to this
    stream, and the next stream the front end multiplexes onto the
    connection lands after them). *)

From Stdlib Require Import String.
Local Open Scope list_scope.
Local Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.

Definition s_connect_m : bytes := s2b "CONNECT"%string.
Definition s_a80 : bytes := s2b "a:80"%string.
Definition smuggled : bytes := s2b "GET /admin HTTP/1.1"%string ++ CRLF_b ++ s2b "host: a"%string ++ CRLF_b ++ CRLF_b.

(** [:method = "CONNECT<HTAB>a:80"], [:scheme = "x"], empty [:path]
    (RFC 9113 §8.3.1 forbids an empty [:path] only for http and https),
    [:authority = "a"]. *)
Definition fl_method_ws : list field :=
  [(pname PkMethod, s_connect_m ++ HTAB :: s_a80); (pname PkScheme, s2b "x"%string);
   (pname PkPath, []); (pname PkAuthority, s2b "a"%string)].

(** The back end: strict but for one RFC 9112 §3 MAY, parsing the
    request line on whitespace. *)
Definition b_ws : Profile :=
  mkProfile false false false false true false false false false false false false
            false false false false false false false false false false false false.

Example ex_method_ws_connect :
  match accept p_loose fl_method_ws [smuggled] [] with
  | Some q => Some (rline t_base q)
  | None => None
  end = Some (s_connect_m ++ HTAB :: s_a80 ++ SP :: SP :: s_HTTP11).
Proof. vm_compute. reflexivity. Qed.

(** One stream forwarded, two requests on the back end: the DATA of the
    stream comes out as [GET /admin]. *)
Example ex_method_ws_smuggles :
  match accept p_loose fl_method_ws [smuggled] [] with
  | Some q => map (fun r => (req_method r, req_target r)) (fst (stream b_ws (serialize t_base q)))
  | None => []
  end = [(s_connect_m, s_a80); (s_get, s2b "/admin"%string)].
Proof. vm_compute. reflexivity. Qed.

(** Both conditions of [unchecked_no_resplit] are needed: with a strict
    request line, the same bytes are refused. *)
Example ex_method_ws_strict_refuses :
  match accept p_loose fl_method_ws [smuggled] [] with
  | Some q => fst (stream strict (serialize t_base q))
  | None => [mkRequest [] [] (0, 0) [] [] []]
  end = [].
Proof. vm_compute. reflexivity. Qed.

(** The checked translator refuses it before writing. *)
Example ex_method_ws_not_clean :
  match accept p_loose fl_method_ws [smuggled] [] with
  | Some q => h1_ok t_base q
  | None => true
  end = false.
Proof. vm_compute. reflexivity. Qed.

(** [:method = CONNECT] with [:path = "a:80"]: malformed by RFC 9113
    §8.5 (a CONNECT request omits [:scheme] and [:path]), but
    [H2Msg.accept] does not model §8.5 and lets it through at
    [PlByteClass] (and at [PlFieldValue]).  Even a strict back end then
    reads a CONNECT and the stream's DATA as a second request. *)
Definition fl_connect_path : list field :=
  [(pname PkMethod, s_connect_m); (pname PkScheme, s2b "http"%string);
   (pname PkPath, s_a80); (pname PkAuthority, s2b "a"%string)].

Definition p_class : mprofile := mkMProfile VFull VFull PlByteClass true.

Example ex_connect_path_smuggles :
  match accept p_class fl_connect_path [smuggled] [] with
  | Some q => map (fun r => (req_method r, req_target r)) (fst (stream strict (serialize t_base q)))
  | None => []
  end = [(s_connect_m, s_a80); (s_get, s2b "/admin"%string)].
Proof. vm_compute. reflexivity. Qed.

(** The checked translator would have written it ([h1_ok] holds: a
    CONNECT with an authority-form target and no content is clean
    HTTP/1.1 -- the content is not empty here, so it does not). *)
Example ex_connect_path_not_clean :
  match accept p_class fl_connect_path [smuggled] [] with
  | Some q => h1_ok t_base q
  | None => true
  end = false.
Proof. vm_compute. reflexivity. Qed.
