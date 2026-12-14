(** * curl 8.24.0 and an RFC recipient on the same status line

    [curl_sl_agree]: when curl ([CurlResp.cstatus], after the "HTTP/"
    check of [curl_go]) and a response profile both read a status line of
    an HTTP/1.x response, they read the same status code and the same
    minor version.  curl's status-line deviations (C4: bytes glued to the
    code; C10: an "HTTP/" line it cannot parse read as HTTP/1.0 200) are
    all on lines that no profile reads as HTTP/1.x ([CurlRespDev]).

    The lemmas before it are about curl's line reader [clines]: a line it
    passes on has no NUL and at most one CR, right before the LF
    ([verify_line], [clines_pend_ok]); and about how its folding relates
    to the RFC's trimming.  The chunked body is in [CurlChunkAgree].

    Not proved: the agreement of the whole response (field section,
    Content-Length and Transfer-Encoding values, the 1xx loop).  There the
    evidence is the differential testing of [diff/curl.py], where every
    difference is one of the deviations of [docs/curl-profile.md]. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Facts Mono Response CurlCore CurlResp.
From FvHttp Require NgxResp NgxRespAgree.
Import ListNotations.


(** ** Bytes *)

Lemma drop_blanks_ltrim u : drop_blanks u = ltrim u.
Proof. induction u as [|b u IH]; simpl; [reflexivity|]. unfold isblank. destruct (is_sp_htab b); auto. Qed.

Lemma rdrop_ltrim u : rdrop_blanks_rev u = ltrim u.
Proof. induction u as [|b u IH]; simpl; [reflexivity|]. unfold isblank. destruct (is_sp_htab b); auto. Qed.

Lemma to_fold_rtrim u : to_fold u = rtrim (strip_cr1 u).
Proof. unfold to_fold, rtrim. rewrite rdrop_ltrim. reflexivity. Qed.

Lemma strip_cr1_snoc u c : strip_cr1 (u ++ [c]) = if byte_eqb c CR then u else u ++ [c].
Proof. unfold strip_cr1. rewrite rev_app_distr. simpl. rewrite rev_involutive. reflexivity. Qed.

Lemma strip_cr1_cases u : (exists v, u = v ++ [CR] /\ strip_cr1 u = v) \/ (strip_cr1 u = u /\ forall v, u <> v ++ [CR]).
Proof.
  destruct (rev u) as [|c r] eqn:E.
  - right. apply (f_equal (@rev _)) in E. rewrite rev_involutive in E. subst. split; [reflexivity|].
    intros v H. destruct v; discriminate.
  - apply (f_equal (@rev _)) in E. rewrite rev_involutive in E. simpl in E. subst u.
    rewrite strip_cr1_snoc. destruct (byte_eqb c CR) eqn:Ec.
    + apply byte_eqb_eq in Ec. subst. left. eauto.
    + right. split; [reflexivity|]. intros v H. apply app_inj_tail in H as [_ ->].
      rewrite (proj2 (byte_eqb_eq CR CR) eq_refl) in Ec. discriminate.
Qed.

Lemma strip_cr1_prefix u : exists w, u = strip_cr1 u ++ w /\ (w = [] \/ w = [CR]).
Proof.
  destruct (strip_cr1_cases u) as [(v & -> & ->)|(-> & _)]; [exists [CR]|exists []]; rewrite ?app_nil_r; auto.
Qed.

(** [strip_cr1] after a nonempty prefix that does not end the string. *)
Lemma strip_cr1_app_sp u w : strip_cr1 (u ++ SP :: w) = u ++ SP :: strip_cr1 w.
Proof.
  destruct (strip_cr1_cases w) as [(v & -> & Ev)|(Ev & Hn)].
  - rewrite Ev. replace (u ++ SP :: v ++ [CR]) with ((u ++ SP :: v) ++ [CR]) by (rewrite <- app_assoc; reflexivity).
    rewrite strip_cr1_snoc. reflexivity.
  - rewrite Ev. destruct (rev w) as [|c r] eqn:E.
    + apply (f_equal (@rev _)) in E. rewrite rev_involutive in E. subst w. simpl.
      replace (u ++ [SP]) with (u ++ [SP]) by reflexivity. rewrite strip_cr1_snoc. reflexivity.
    + apply (f_equal (@rev _)) in E. rewrite rev_involutive in E. simpl in E. subst w.
      replace (u ++ SP :: rev r ++ [c]) with ((u ++ SP :: rev r) ++ [c]) by (rewrite <- app_assoc; reflexivity).
      rewrite strip_cr1_snoc. destruct (byte_eqb c CR) eqn:Ec; [|rewrite <- app_assoc; reflexivity].
      apply byte_eqb_eq in Ec. subst. exfalso. exact (Hn _ eq_refl).
Qed.

Lemma ltrim_app_nb v c w : is_sp_htab c = false -> ltrim (v ++ c :: w) = ltrim v ++ c :: w.
Proof. intros Hc. induction v as [|b v IH]; simpl; [rewrite Hc; reflexivity|]. destruct (is_sp_htab b); auto. Qed.

Lemma ltrim_strip_cr1 u : ltrim (strip_cr1 u) = strip_cr1 (ltrim u).
Proof.
  destruct (strip_cr1_cases u) as [(v & -> & Ev)|(Ev & Hn)].
  - rewrite Ev, (ltrim_app_nb v CR [] eq_refl), strip_cr1_snoc. reflexivity.
  - rewrite Ev. destruct (strip_cr1_cases (ltrim u)) as [(v & Ev2 & _)|(E2 & _)]; [|auto].
    exfalso. destruct (ltrim_split u) as (w & Ew & _). rewrite Ev2 in Ew.
    apply (Hn (w ++ v)). rewrite Ew, <- app_assoc. reflexivity.
Qed.

Lemma isblank_not_cr b : isblank b = true -> byte_eqb b CR = false.
Proof. unfold isblank, is_sp_htab. destruct b; try reflexivity; discriminate. Qed.

Lemma blank_crf b : isblank b = true -> crf b = true.
Proof. intros H. unfold crf. rewrite (isblank_not_cr _ H). reflexivity. Qed.

Lemma crfree_cons b u : crfree (b :: u) <-> crf b = true /\ crfree u.
Proof. unfold crfree. split; [intros H; inversion H; auto|intros [H1 H2]; constructor; auto]. Qed.

(** ** [Curl_verify_header] on a field line *)

Lemma index_of_some c u i : index_of c u = Some i -> exists p s, u = p ++ c :: s /\ length p = i /\ ~ In c p.
Proof.
  revert i; induction u as [|b u IH]; intros i H; simpl in H; [discriminate|].
  destruct (byte_eqb b c) eqn:E.
  - injection H as <-. apply byte_eqb_eq in E. subst. exists [], u. simpl. auto.
  - destruct (index_of c u) as [j|] eqn:Ej; [|discriminate]. injection H as <-.
    destruct (IH j eq_refl) as (p & s & -> & Hl & Hn). exists (b :: p), s. simpl. split; [reflexivity|].
    split; [lia|]. intros [Hb|Hb]; [subst; rewrite (proj2 (byte_eqb_eq c c) eq_refl) in E; discriminate|auto].
Qed.

Lemma index_of_none c u : index_of c u = None -> ~ In c u.
Proof.
  induction u as [|b u IH]; simpl; [auto|]. destruct (byte_eqb b c) eqn:E; [discriminate|].
  destruct (index_of c u); [discriminate|]. intros _ [Hb|Hb]; [subst; rewrite (proj2 (byte_eqb_eq c c) eq_refl) in E; discriminate|].
  exact (IH eq_refl Hb).
Qed.

Lemma notin_crfree u : ~ In CR u -> crfree u.
Proof.
  induction u as [|b u IH]; intros H; [constructor|]. constructor.
  - unfold crf. destruct (byte_eqb b CR) eqn:E; [apply byte_eqb_eq in E; subst; exfalso; apply H; left; auto|reflexivity].
  - apply IH. intros Hc. apply H. right. exact Hc.
Qed.

Lemma crfree_notin u : crfree u -> ~ In CR u.
Proof.
  induction 1 as [|b u Hb _ IH]; [auto|]. intros [E|E]; [subst; unfold crf in Hb; rewrite (proj2 (byte_eqb_eq CR CR) eq_refl) in Hb; discriminate|auto].
Qed.

Lemma existsb_nul_false u : existsb (byte_eqb NUL) u = false -> ~ In NUL u.
Proof.
  induction u as [|b u IH]; simpl; [auto|]. intros H. apply orb_false_iff in H as [H1 H2].
  intros [E|E]; [subst; rewrite (proj2 (byte_eqb_eq NUL NUL) eq_refl) in H1; discriminate|exact (IH H2 E)].
Qed.

Lemma verify_line acc k : verify_header (acc ++ [LF]) k = true -> crfree (strip_cr1 acc) /\ ~ In NUL acc.
Proof.
  unfold verify_header. intros H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [Hcr Hnul].
  split.
  - destruct (index_of CR (acc ++ [LF])) as [i|] eqn:Ei.
    + destruct (index_of_some _ _ _ Ei) as (p & s & Es & Hl & Hn).
      rewrite length_app in Hcr. simpl in Hcr.
      apply negb_true_iff, orb_false_iff in Hcr as [_ Hcr]. apply Nat.ltb_ge in Hcr.
      (* the CR is the last byte of acc *)
      destruct (list_eq_dec Byte.byte_eq_dec s [LF]) as [->|Hs].
      * replace (p ++ [CR; LF]) with ((p ++ [CR]) ++ [LF]) in Es by (rewrite <- app_assoc; reflexivity).
        apply app_inj_tail in Es as [-> _]. rewrite strip_cr1_snoc. simpl. apply notin_crfree. exact Hn.
      * exfalso. assert (Hlen : length (acc ++ [LF]) = length (p ++ CR :: s)) by (rewrite Es; reflexivity).
        rewrite !length_app in Hlen. simpl in Hlen.
        destruct s as [|b s'].
        { apply app_inj_tail in Es as [_ E]. discriminate. }
        destruct s' as [|b' s'']; [|simpl in Hlen; lia].
        replace (p ++ [CR; b]) with ((p ++ [CR]) ++ [b]) in Es by (rewrite <- app_assoc; reflexivity).
        apply app_inj_tail in Es as [_ E]. apply Hs. rewrite E. reflexivity.
    + apply index_of_none in Ei. apply notin_crfree. intros Hc. apply Ei.
      destruct (strip_cr1_prefix acc) as (w & Ew & _). apply in_or_app. left. rewrite Ew. apply in_or_app. left. exact Hc.
  - apply negb_true_iff in Hnul. apply existsb_nul_false in Hnul. intros Hc. apply Hnul, in_or_app. left. exact Hc.
Qed.

(** ** Lines of the field section, curl's side *)

Lemma rtrim_prefix u : exists w, u = rtrim u ++ w /\ Forall (fun b => is_sp_htab b = true) w.
Proof. exact (rtrim_split u). Qed.

Lemma blanks_no_nul w : Forall (fun b => is_sp_htab b = true) w -> ~ In NUL w.
Proof. induction 1 as [|b w Hb _ IH]; [auto|]. intros [E|E]; [subst; discriminate|auto]. Qed.

Lemma clines_pend_ok fuel eof n acc x ls x2 :
  clines fuel eof n (Some acc) x = LEnd ls x2 -> crfree (strip_cr1 acc) /\ ~ In NUL acc.
Proof.
  revert n acc x ls x2. induction fuel as [|f IH]; intros n acc x ls x2 H; [discriminate|].
  cbn [clines] in H. destruct x as [|b y]; [unfold eof_end in H; destruct eof; discriminate|].
  destruct (isblank b) eqn:Eb.
  - destruct (drop_blanks (b :: y)) as [|c z] eqn:Ed; [unfold eof_end in H; destruct eof; discriminate|].
    destruct (split_lf (c :: z)) as [[r2 y']|]; [|unfold eof_end in H; destruct eof; discriminate].
    destruct (IH _ _ _ _ _ H) as [Hcr Hnul].
    rewrite strip_cr1_app_sp in Hcr. apply crfree_app in Hcr as [Hcr _].
    rewrite to_fold_rtrim in Hcr, Hnul.
    destruct (rtrim_split (strip_cr1 acc)) as (w & Ew & Hw).
    destruct (strip_cr1_prefix acc) as (w' & Ew' & Hw').
    split.
    + rewrite Ew. apply crfree_app. split; [exact Hcr|]. apply sp_htab_crfree. exact Hw.
    + intros Hin. rewrite Ew', Ew in Hin. apply in_app_or in Hin as [Hin|Hin]; [apply in_app_or in Hin as [Hin|Hin]|].
      * apply Hnul, in_or_app. left. exact Hin.
      * exact (blanks_no_nul _ Hw Hin).
      * destruct Hw' as [ -> | -> ]; [destruct Hin|destruct Hin as [E|[]]; discriminate].
  - destruct (verify_header (acc ++ [LF]) (n + 2)) eqn:Ev; [|discriminate].
    exact (verify_line _ _ Ev).
Qed.

(** ** The status line *)

Local Abbreviation dv := NgxResp.dv.

Lemma digit_isdigit b : NgxResp.digit b = true -> isdigit b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma digit_notblank b : NgxResp.digit b = true -> isblank b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma lws_notdigit b : is_lenient_ws b = true -> isdigit b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma digit_one d : NgxResp.digit d = true -> bnat d - 48 = 1 -> d = x31.
Proof. destruct d; vm_compute; intros H E; first [discriminate H | discriminate E | reflexivity]. Qed.

Lemma at_app_l u v i : i < length u -> at_ (u ++ v) i = at_ u i.
Proof. intros H. unfold at_. apply app_nth1. exact H. Qed.

Lemma parse_status_1 d2 rest :
  parse_status ([x48; x54; x54; x50; x2f; x31; x2e; d2] ++ rest) =
  if (byte_eqb d2 x30 || byte_eqb d2 x31) && isblank (at_ rest 0) && digits3 rest 1
  then SFine (10 + (bnat d2 - 48)) (code_at rest 1) else SFail.
Proof. reflexivity. Qed.

(** If curl and an RFC recipient both read the status line [c] (the line
    without its line ending) of an HTTP/1.x response, they read the same
    status code, and the same minor version. *)
Theorem curl_sl_agree rp c e mi st rs ver code :
  (e = [LF] \/ e = [CR; LF]) ->
  ci_prefix s_HTTP_slash (c ++ e) = true ->
  cstatus (c ++ e) = Some (ver, code) ->
  StatusLine rp c (1, mi) st rs ->
  code = st /\ ver = 10 + mi.
Proof.
  intros He Hpre H Hs. unfold cstatus in H.
  destruct (verify_header (c ++ e) 1); [|discriminate].
  assert (Hsl : forall d1 d2 w1 a b cc rest,
    NgxResp.digit d1 = true -> NgxResp.digit d2 = true ->
    NgxResp.digit a = true -> NgxResp.digit b = true -> NgxResp.digit cc = true ->
    w1 <> [] -> Forall (fun z => is_lenient_ws z = true) w1 ->
    c = [x48; x54; x54; x50; x2f; d1; x2e; d2] ++ w1 ++ [a; b; cc] ++ rest ->
    version_of [x48; x54; x54; x50; x2f; d1; x2e; d2] = (1, mi) ->
    st = decimal_value [a; b; cc] -> code = st /\ ver = 10 + mi).
  { intros d1 d2 w1 a b cc rest Hd1 Hd2 Ha Hb Hc Hw0 Hw -> Hv ->.
    unfold version_of in Hv. cbn [nth] in Hv. injection Hv as Hv1 Hv2.
    pose proof (digit_one d1 Hd1 Hv1) as ->.
    rewrite <- !app_assoc in H. rewrite parse_status_1 in H.
    destruct w1 as [|z w1']; [congruence|]. inversion Hw as [|? ? Hz Hw']; subst.
    destruct ((byte_eqb d2 x30 || byte_eqb d2 x31)); [|discriminate].
    cbn [at_ nth app andb] in H.
    destruct (isblank z); [|discriminate]. cbn [andb] in H.
    destruct w1' as [|z' w1''].
    - unfold digits3, at_ in H. cbn [app nth] in H. rewrite (digit_isdigit a Ha), (digit_isdigit b Hb), (digit_isdigit cc Hc) in H.
      cbn [andb] in H. cbv beta iota in H.
      destruct ((10 + (bnat d2 - 48) =? 10) || (10 + (bnat d2 - 48) =? 11)); [|discriminate].
      injection H as <- <-. split; [|lia].
      unfold code_at, at_. cbn [nth app]. rewrite NgxRespAgree.dec3. unfold dv, NgxResp.dv. lia.
    - inversion Hw' as [|? ? Hz' _]; subst.
      unfold digits3, at_ in H. cbn [app nth] in H. rewrite (lws_notdigit z' Hz') in H. cbn [andb] in H. discriminate. }
  remember (1, mi) as vv eqn:Evv.
  destruct Hs as [v s r Hv Hst Hr | w0 v w1 s rest _ H0 H1 Hv Hst Hrs Hr].
  - destruct (NgxRespAgree.version_shape v Hv) as (d1 & d2 & -> & Hd1 & Hd2).
    destruct (NgxRespAgree.status_shape s Hst) as (a & b & cc & -> & Ha & Hb & Hc).
    apply (Hsl d1 d2 [SP] a b cc (SP :: r)); auto; try discriminate; try (repeat constructor; fail); try reflexivity.
  - destruct w0 as [|z w0'].
    2:{ exfalso. pose proof (star_charclass lenient_ws _ eq_refl H0) as Hz. inversion Hz as [|? ? Hz0 _]; subst.
        cbn [app ci_prefix s_HTTP_slash] in Hpre. revert Hpre Hz0. clear. destruct z; vm_compute; congruence. }
    destruct (NgxRespAgree.version_shape v Hv) as (d1 & d2 & -> & Hd1 & Hd2).
    destruct (NgxRespAgree.status_shape s Hst) as (a & b & cc & -> & Ha & Hb & Hc).
    destruct (plus_charclass lenient_ws _ eq_refl H1) as [Hw0 Hw].
    apply (Hsl d1 d2 w1 a b cc rest); auto.
Qed.
