(** * curl 8.24.0 and an RFC recipient on a whole response

    [curl_resp_agree]: when curl ([CurlResp.curl_resp]) accepts a response
    and a client with any response profile that rejects obs-fold, does not
    consume whitespace-led lines and does not strip whitespace before the
    colon reads a final response (status 200 or more) from the same bytes,
    to a request that is not CONNECT, both read the same status code, the
    same content, and stop at the same byte; curl saw no interim response
    and the header section was complete.

    The hypotheses, each tied to a deviation of [docs/curl-profile.md]:
    - [te_chunked_last]: if a Transfer-Encoding element is chunked, the
      last one is.  This excludes C13 (chunked on one line, identity on a
      later one), where every profile disagrees with curl
      ([te_chunked_last_c13]: the witness of
      [CurlRespDev.curl_dev_te_chunked_identity] violates it).
    - [length x <= CURL_OFF_T_MAX]: excludes C7 (an overflowing
      Content-Length, which curl ignores).
    - no obs-fold ([unfold_obs_fold]), no whitespace-led lines
      ([consume_ws_lines]): curl folds such lines into the previous one;
      no whitespace before the colon ([ws_colon], C5).
    - the chunk profile choices of [CurlChunkAgree.curl_cchunked_agree].

    The proof relates curl's line reader [clines] to [XFields]
    ([clines_fields]: each line curl passes on is [name ":" value],
    perhaps with a CR, for the field the RFC reads), then follows
    [interp] line by line: Content-Length through [cl_loop]
    ([cl_line_ok]), Transfer-Encoding through [te_loop] ([te_line_chunk]:
    the line sets curl's chunked decoder exactly when one of its list
    elements has coding name "chunked"). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Facts Mono Response Deviation CurlCore CurlResp.
From FvHttp Require HapReqLine HapReq NgxRespAgree CurlRespAgree CurlChunkAgree CurlRespDev.
Import ListNotations.

Local Abbreviation all := HapReqLine.all.
Local Abbreviation nocrlf := HapReqLine.nocrlf.

(** ** Lines *)

Lemma strip_cr_some raw c : strip_cr raw = Some c -> raw = c ++ [CR].
Proof.
  unfold strip_cr. destruct (rev raw) as [|b r] eqn:E; [discriminate|].
  destruct (byte_eqb b CR) eqn:Eb; [|discriminate]. apply byte_eqb_eq in Eb. subst.
  intros H. injection H as <-. rewrite <- (rev_involutive raw), E. reflexivity.
Qed.

Lemma pline_nil p pos x x1 : pline p pos x = LOk [] x1 ->
  exists raw, split_lf x = Some (raw, x1) /\ (raw = [] \/ raw = [CR]).
Proof.
  unfold pline, line, next_line. destruct (split_lf x) as [[raw z]|]; [|discriminate].
  destruct (strip_cr raw) as [c0|] eqn:Es.
  - intros H. injection H as Hc <-. exists raw. split; [reflexivity|].
    assert (c0 = []) by (destruct (bare_cr p pos); [destruct c0; [reflexivity|discriminate]|exact Hc]).
    subst. right. exact (strip_cr_some _ _ Es).
  - destruct (bare_lf p pos); [|discriminate]. intros H. injection H as Hc <-. exists raw. split; [reflexivity|].
    left. destruct (bare_cr p pos); [destruct raw; [reflexivity|discriminate]|exact Hc].
Qed.

Lemma sub_head (bcr : bool) (b0 b : byte) : (if bcr then sub_byte CR SP b0 else b0) = b -> is_sp_htab b = false -> b0 = b.
Proof.
  destruct bcr; [|auto]. unfold sub_byte. destruct (byte_eqb b0 CR) eqn:E; [|auto].
  intros <-. discriminate.
Qed.

Lemma pline_cons p pos x b c x1 : pline p pos x = LOk (b :: c) x1 -> is_sp_htab b = false ->
  exists raw', split_lf x = Some (b :: raw', x1).
Proof.
  intros H Hb. unfold pline, line, next_line in H. destruct (split_lf x) as [[raw z]|]; [|discriminate].
  assert (Hg : forall c0, (if bare_cr p pos then map (sub_byte CR SP) c0 else c0) = b :: c ->
                 exists b0 c0', c0 = b0 :: c0' /\ b0 = b).
  { intros c0 Hc0. destruct c0 as [|b0 c0']; [destruct (bare_cr p pos); discriminate|].
    exists b0, c0'. split; [reflexivity|]. apply (sub_head (bare_cr p pos) b0 b); [|exact Hb].
    destruct (bare_cr p pos); injection Hc0; auto. }
  destruct (strip_cr raw) as [c0|] eqn:Es.
  - injection H as Hc <-. destruct (Hg c0 Hc) as (b0 & c0' & -> & ->).
    exists (c0' ++ [CR]). rewrite (strip_cr_some _ _ Es). reflexivity.
  - destruct (bare_lf p pos); [|discriminate]. injection H as Hc <-.
    destruct (Hg raw Hc) as (b0 & c0' & -> & ->). exists c0'. reflexivity.
Qed.

Lemma name_head (n r : bytes) : matches field_name n -> exists a n', n = a :: n' /\ is_sp_htab a = false /\ byte_eqb a CR = false.
Proof.
  intros Hn. destruct n as [|a n']; [destruct (plus_charclass _ _ (eq_refl : charclass tchar = true) Hn) as [H _]; congruence|].
  exists a, n'. split; [reflexivity|]. split.
  - exact (HapReq.name_head_not_ws (a :: n') r a (n' ++ COLON :: r) Hn eq_refl).
  - pose proof (alpha_ok_sound _ _ _ crf_field_name Hn) as Hf. inversion Hf; subst.
    unfold crf in H1. apply negb_true_iff. exact H1.
Qed.

Lemma xf_head p pos x fs x' : XFields rfc_hdev p pos x fs x' ->
  exists b y, x = b :: y /\ isblank b = false.
Proof.
  intros HX. destruct HX as [x x' E | x x1 n r fs x' E Hn _ _ | x x1 x2 n r r' fs x' Hxd _ _ _ _ _]; [| |discriminate Hxd].
  - destruct (pline_nil _ _ _ _ E) as (raw & Es & [-> | ->]); apply split_lf_spec in Es as [-> _];
      eexists _, _; split; reflexivity.
  - unfold xline in E. cbn [cr_run rfc_hdev] in E.
    destruct (name_head n r Hn) as (a & n' & -> & Ha & _).
    destruct (pline_cons _ _ _ a _ _ E Ha) as (raw' & Es). apply split_lf_spec in Es as [-> _].
    eexists _, _. split; [reflexivity|]. exact Ha.
Qed.

(** A line curl verified: content without CR or LF, then CRLF or LF. *)
Lemma verified_shape raw x1 k : ~ In LF raw -> verify_header (raw ++ [LF]) k = true ->
  exists e, HapReqLine.eol_ok e /\ raw ++ LF :: x1 = strip_cr1 raw ++ e ++ x1 /\
            all nocrlf (strip_cr1 raw) /\ ~ In NUL raw /\
            (raw = strip_cr1 raw \/ raw = strip_cr1 raw ++ [CR]).
Proof.
  intros Hlf Hv. destruct (CurlRespAgree.verify_line _ _ Hv) as [Hcr Hnul].
  destruct (CurlRespAgree.strip_cr1_prefix raw) as (w & Ew & Hw).
  assert (Hall : all nocrlf (strip_cr1 raw)).
  { unfold all. apply Forall_forall. intros b Hb. unfold nocrlf, HapReqLine.hap_crlf.
    pose proof (proj1 (Forall_forall _ _) Hcr b Hb) as Hc. unfold crf in Hc. apply negb_true_iff in Hc. rewrite Hc.
    destruct (byte_eqb b LF) eqn:El; [|reflexivity]. apply byte_eqb_eq in El. subst.
    exfalso. apply Hlf. rewrite Ew. apply in_or_app. left. exact Hb. }
  destruct Hw as [-> | ->].
  - rewrite app_nil_r in Ew. exists [LF]. split; [right; reflexivity|]. rewrite <- Ew.
    split; [reflexivity|]. split; [rewrite <- Ew in Hall; exact Hall|]. split; [exact Hnul|left; reflexivity].
  - exists [CR; LF]. split; [left; reflexivity|]. split; [|auto]. rewrite Ew at 1. rewrite <- app_assoc. reflexivity.
Qed.

Lemma fvalue_nonul p pos r : ~ In NUL r -> fvalue p pos r = r.
Proof.
  intros H. unfold fvalue. destruct (nul_sp p pos); [|reflexivity].
  induction r as [|b r IH]; [reflexivity|]. cbn [map].
  rewrite IH by (intros Hi; apply H; right; exact Hi). unfold sub_byte.
  destruct (byte_eqb b x00) eqn:E; [|reflexivity].
  exfalso. apply byte_eqb_eq in E. subst. apply H. left. reflexivity.
Qed.

(** The field each line curl passes on stands for. *)
Definition crel (l : bytes) (f : field) : Prop :=
  exists n r e, l = n ++ COLON :: r ++ e /\ (e = [] \/ e = [CR]) /\ f = (n, trim r) /\
    matches field_name n /\ all nocrlf r /\ ~ In NUL r.

Lemma all_app_inv P u v : all P (u ++ v) -> all P u /\ all P v.
Proof. unfold all. intros H. apply Forall_app in H. exact H. Qed.

Theorem clines_fields p x fs x' : XFields rfc_hdev p PFields x fs x' ->
  forall fuel eof n, length x < fuel ->
  (exists ls, clines fuel eof n None x = LEnd ls x' /\ Forall2 crel ls fs /\ length x' <= length x) \/
  (exists ls, clines fuel eof n None x = LBad ls).
Proof.
  induction 1 as [x x' E | x x1 nm r fs x' E Hn Hv HX IH | x x1 x2 nm r r' fs x' Hxd _ _ _ _ _ _]; intros fuel eof k Hf; [| |discriminate Hxd].
  - destruct fuel as [|f]; [lia|]. destruct (pline_nil _ _ _ _ E) as (raw & Es & Hr).
    pose proof (split_lf_length _ _ _ Es) as Hlen.
    left. exists []. cbn [clines]. rewrite Es.
    destruct Hr as [-> | ->]; (split; [reflexivity|split; [constructor|lia]]).
  - unfold xline in E. cbn [cr_run rfc_hdev] in E.
    destruct (name_head nm r Hn) as (a & n' & En & Ha & Hacr).
    rewrite En in E. cbn [app] in E.
    destruct (pline_cons _ _ _ a _ _ E Ha) as (raw' & Es).
    pose proof (split_lf_spec _ _ _ Es) as [Ex Hlf].
    assert (Hlx : length x = S (S (length raw' + length x1))) by (rewrite Ex; cbn [length app]; rewrite length_app; cbn [length]; lia).
    destruct fuel as [|[|f]]; [lia|lia|].
    cbn [clines]. rewrite Es. rewrite Hacr.
    destruct (xf_head _ _ _ _ _ HX) as (b1 & y & Ex1 & Hb1).
    cbn [clines]. rewrite Ex1, Hb1. rewrite <- Ex1.
    destruct (verify_header ((a :: raw') ++ [LF]) (k + 2)) eqn:Ev; [|right; eexists; reflexivity].
    destruct (verified_shape (a :: raw') x1 _ Hlf Ev) as (e & He & Exe & Hall & Hnul & Hraw).
    rewrite Ex in E. rewrite Exe in E.
    destruct (HapReq.pline_any _ _ _ _ _ Hall He _ _ E) as [Ec _].
    destruct (IH f eof (S k) ltac:(lia)) as [(ls & El & Hrel & Hl)|(ls & El)].
    + left. exists ((a :: raw') :: ls). rewrite El. cbn [lcons]. split; [reflexivity|]. split; [|lia].
      rewrite <- Ec in Hall, Hraw.
      change (all nocrlf ((a :: n') ++ COLON :: r)) in Hall.
      apply all_app_inv in Hall as [_ Hr]. unfold all, HapReqLine.all in Hr. apply Forall_inv_tail in Hr.
      assert (Hnr : ~ In NUL r).
      { intros Hi. apply Hnul. assert (Hi2 : In NUL (a :: n' ++ COLON :: r)) by (right; apply in_or_app; right; right; exact Hi).
        destruct Hraw as [E1|E1]; rewrite E1; [exact Hi2|apply in_or_app; left; exact Hi2]. }
      cbn [name_kept rfc_hdev ignore_bad_names app]. constructor; [|exact Hrel].
      unfold vtrim. cbn [trim_sp_only rfc_hdev]. rewrite fvalue_nonul by exact Hnr.
      assert (Hle : exists e0, a :: raw' = nm ++ COLON :: r ++ e0 /\ (e0 = [] \/ e0 = [CR])).
      { rewrite En. destruct Hraw as [Hr1|Hr1]; rewrite Hr1; [exists []|exists [CR]]; cbn [app];
          rewrite <- ?app_assoc, ?app_nil_r; cbn [app]; auto. }
      destruct Hle as (e0 & He0 & He0').
      exists nm, r, e0. exact (conj He0 (conj He0' (conj eq_refl (conj Hn (conj Hr Hnr))))).
    + right. exists ((a :: raw') :: ls). rewrite El. reflexivity.
Qed.

(** ** Transfer-Encoding: [te_loop] against [list_elems] *)

Definition na (u : bytes) : Prop := Forall (fun b => above_sp b = false) u.
Definition nc (u : bytes) : Prop := Forall (fun b => byte_eqb b COMMA = false) u.

Lemma tchar_above b : is_tchar b = true -> above_sp b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma namelen_na u : na u -> forall i best, namelen_go i best u = best.
Proof.
  induction 1 as [|b u Hb _ IH]; intros i best; [reflexivity|]. cbn [namelen_go]. rewrite Hb. apply IH.
Qed.

Lemma namelen_app u t : na t -> forall i best, namelen_go i best (u ++ t) = namelen_go i best u.
Proof.
  intros Ht. induction u as [|b u IH]; intros i best; cbn [app namelen_go]; [apply namelen_na; exact Ht|]. apply IH.
Qed.

Lemma namelen_shape u : forall i best,
  (na u /\ namelen_go i best u = best) \/
  (exists u1 u2, u = u1 ++ u2 /\ u1 <> [] /\ na u2 /\ above_sp (last u1 x00) = true /\
                 namelen_go i best u = i + length u1).
Proof.
  induction u as [|b u IH]; intros i best; [left; split; [constructor|reflexivity]|].
  cbn [namelen_go]. destruct (IH (S i) (if above_sp b then S i else best)) as [[Hna E]|(u1 & u2 & -> & Hne & Hna & Hl & E)].
  - destruct (above_sp b) eqn:Eb.
    + right. exists [b], u. repeat split; auto; [discriminate|]. rewrite E. cbn [length]. lia.
    + left. split; [constructor; auto|exact E].
  - right. exists (b :: u1), u2. repeat split; auto; [discriminate| |].
    + destruct u1 as [|c u1']; [congruence|]. exact Hl.
    + rewrite E. cbn [length]. lia.
Qed.

Lemma skip_bc_app u y : Forall (fun b => isblank b || byte_eqb b COMMA = true) u ->
  skip_blank_comma (u ++ y) = skip_blank_comma y.
Proof. induction 1 as [|b u Hb _ IH]; [reflexivity|]. cbn [app skip_blank_comma]. rewrite Hb. exact IH. Qed.

Lemma skip_bc_stop c y : isblank c = false -> byte_eqb c COMMA = false -> skip_blank_comma (c :: y) = c :: y.
Proof. intros H1 H2. cbn [skip_blank_comma]. rewrite H1, H2. reflexivity. Qed.

Lemma skip_bc_forall (P : byte -> bool) t : Forall (fun b => P b = true) t -> Forall (fun b => P b = true) (skip_blank_comma t).
Proof. induction 1 as [|b t Hb Ht IH]; [constructor|]. cbn [skip_blank_comma]. destruct (_ || _); auto. Qed.

Definition tstep (seg : bytes) (hc : bool) (h : hst) : option (hst * bool) :=
  let nl := namelen_go 0 0 seg in
  let name := firstn nl seg in
  if nl =? 0 then Some (h, hc)
  else if (nl =? 7) && ci_prefix s_chunked_c name then Some (set_chunk h, true)
  else if hc then None
  else if (nl =? 8) && ci_prefix s_identity_c name then Some (h, hc)
  else None.

Lemma te_loop_unfold f v hc h : te_loop (S f) v hc h =
  let (seg, v2) := span not_comma (skip_blank_comma v) in
  match tstep seg hc h with
  | None => None
  | Some (h', hc') => match v2 with [] => Some h' | _ => te_loop f v2 hc' h' end
  end.
Proof. reflexivity. Qed.

Lemma te_loop_skip f v v' hc h : skip_blank_comma v = skip_blank_comma v' -> te_loop (S f) v hc h = te_loop (S f) v' hc h.
Proof. intros E. rewrite !te_loop_unfold, E. reflexivity. Qed.

Lemma na_nc_tail f t hc h : na t -> nc t -> te_loop (S f) t hc h = Some h.
Proof.
  intros Hna Hnc. rewrite te_loop_unfold.
  assert (Hc : Forall (fun b => not_comma b = true) (skip_blank_comma t)).
  { apply skip_bc_forall. eapply Forall_impl; [|exact Hnc]. intros b Hb. unfold not_comma. rewrite Hb. reflexivity. }
  rewrite (CurlChunkAgree.span_all _ _ Hc). unfold tstep.
  assert (Hn : na (skip_blank_comma t)).
  { assert (H1 : Forall (fun b => negb (above_sp b) = true) (skip_blank_comma t)).
    { apply skip_bc_forall. eapply Forall_impl; [|exact Hna]. intros b Hb. rewrite Hb. reflexivity. }
    eapply Forall_impl; [|exact H1]. intros b Hb. apply negb_true_iff. exact Hb. }
  rewrite (namelen_na _ Hn). reflexivity.
Qed.

Lemma ci_prefix_lower s : forall w, ci_prefix s w = true -> length w = length s -> lower w = lower s.
Proof.
  induction s as [|a s IH]; intros w H Hl; destruct w as [|b w]; try discriminate; [reflexivity|].
  cbn [ci_prefix] in H. apply andb_true_iff in H as [Hab H]. unfold ci_eqb in Hab. apply byte_eqb_eq in Hab.
  cbn [lower map]. cbn [length] in Hl. fold (lower w) (lower s). rewrite (IH w H ltac:(lia)), Hab. reflexivity.
Qed.

Lemma ltrim_app a b : ltrim (a ++ b) = match ltrim a with [] => ltrim b | _ => ltrim a ++ b end.
Proof.
  induction a as [|c a IH]; [reflexivity|]. cbn [app ltrim]. destruct (is_sp_htab c); [exact IH|reflexivity].
Qed.

Lemma rtrim_keep u1 u2 : u1 <> [] -> is_sp_htab (last u1 x00) = false ->
  exists j j', rtrim (u1 ++ u2) = u1 ++ j /\ u2 = j ++ j'.
Proof.
  intros Hne Hl. unfold rtrim. rewrite rev_app_distr, ltrim_app.
  assert (Hr : ltrim (rev u1) = rev u1).
  { rewrite (app_removelast_last x00 Hne). rewrite rev_app_distr. cbn [rev app ltrim]. rewrite Hl. reflexivity. }
  destruct (ltrim (rev u2)) as [|c r] eqn:E.
  - exists [], u2. rewrite Hr, rev_involutive, app_nil_r. auto.
  - exists (rev (c :: r)). destruct (rtrim_split u2) as (w & Ew & _). exists w.
    rewrite rev_app_distr, rev_involutive. split; [reflexivity|]. unfold rtrim in Ew. rewrite E in Ew. exact Ew.
Qed.

Lemma lower_chunked : lower s_chunked_c = s_chunked. Proof. vm_compute. reflexivity. Qed.
Lemma lower_identity_ne : bytes_eqb s_chunked (lower s_identity_c) = false. Proof. vm_compute. reflexivity. Qed.

Lemma tchar_of_lower u w : lower u = w -> Forall (fun b => is_tchar b = true) w -> Forall (fun b => is_tchar b = true) u.
Proof.
  intros <- H. unfold lower in H. apply Forall_map in H. eapply Forall_impl; [|exact H].
  intros b Hb. rewrite <- NgxRespAgree.tchar_lower. exact Hb.
Qed.

Lemma coding_name_keep u1 u2 j j' : Forall (fun b => is_tchar b = true) u1 -> na u2 -> u2 = j ++ j' ->
  coding_name (u1 ++ j) = lower u1.
Proof.
  intros Ht Hna ->. unfold coding_name. rewrite span_app; [reflexivity|exact Ht|].
  destruct j as [|b j]; [exact I|]. inversion Hna as [|? ? Hb _]; subst.
  destruct (is_tchar b) eqn:E; [|reflexivity]. rewrite (tchar_above b E) in Hb. discriminate.
Qed.

Lemma quote_above : above_sp x22 = true. Proof. reflexivity. Qed.
Lemma quote_not_tchar : is_tchar x22 = false. Proof. reflexivity. Qed.

Lemma no_quote u1 u2 : Forall (fun b => is_tchar b = true) u1 -> na u2 -> ~ In x22 (u1 ++ u2).
Proof.
  intros Ht Hna Hi. apply in_app_or in Hi as [Hi|Hi].
  - pose proof (proj1 (Forall_forall _ _) Ht _ Hi). cbv beta in H. rewrite quote_not_tchar in H. discriminate.
  - pose proof (proj1 (Forall_forall _ _) Hna _ Hi). cbv beta in H. rewrite quote_above in H. discriminate.
Qed.

Lemma tstep_class q t hc h h1 hc1 : na t ->
  tstep (q ++ t) hc h = Some (h1, hc1) ->
  ~ In x22 q /\
  ((h1 = set_chunk h /\ hc1 = true /\ bytes_eqb s_chunked (coding_name (rtrim q)) = true) \/
   (h1 = h /\ bytes_eqb s_chunked (coding_name (rtrim q)) = false)).
Proof.
  intros Ht H. unfold tstep in H. rewrite (namelen_app q t Ht) in H.
  destruct (namelen_shape q 0 0) as [[Hna E]|(u1 & u2 & Eq & Hne & Hna2 & Hlast & E)]; rewrite E in H.
  - cbn [Nat.eqb] in H. injection H as <- <-. split.
    + intros Hi. pose proof (proj1 (Forall_forall _ _) Hna _ Hi). cbv beta in H. rewrite quote_above in H. discriminate.
    + right. split; [reflexivity|].
      destruct (rtrim_split q) as (w & Ew & _). destruct (rtrim q) as [|b r]; [reflexivity|].
      assert (Hb : above_sp b = false) by (apply (proj1 (Forall_forall _ _) Hna); rewrite Ew; left; reflexivity).
      unfold coding_name. cbn [span]. destruct (is_tchar b) eqn:Et; [rewrite (tchar_above b Et) in Hb; discriminate|].
      reflexivity.
  - rewrite Nat.add_0_l in H.
    assert (Hn : firstn (length u1) (q ++ t) = u1) by (rewrite Eq, <- app_assoc, firstn_app, Nat.sub_diag, firstn_all; cbn [firstn]; apply app_nil_r).
    rewrite Hn in H.
    destruct (length u1 =? 0) eqn:E0; [destruct u1; [congruence|discriminate]|].
    assert (Hlb : is_sp_htab (last u1 x00) = false) by (destruct (last u1 x00); vm_compute in Hlast |- *; first [discriminate Hlast | reflexivity]).
    destruct (rtrim_keep u1 u2 Hne Hlb) as (j & j' & Er & Ej).
    rewrite Eq, Er.
    destruct ((length u1 =? 7) && ci_prefix s_chunked_c u1) eqn:Ech.
    + apply andb_true_iff in Ech as [E7 Ech]. apply Nat.eqb_eq in E7.
      pose proof (ci_prefix_lower _ _ Ech E7) as Hlw. rewrite lower_chunked in Hlw.
      assert (Ht1 : Forall (fun b => is_tchar b = true) u1) by (apply (tchar_of_lower _ _ Hlw); vm_compute; repeat constructor).
      injection H as <- <-. split; [exact (no_quote _ _ Ht1 Hna2)|].
      left. split; [reflexivity|]. split; [reflexivity|]. rewrite (coding_name_keep _ _ _ _ Ht1 Hna2 Ej), Hlw. reflexivity.
    + destruct hc; [discriminate|].
      destruct ((length u1 =? 8) && ci_prefix s_identity_c u1) eqn:Eid; [|discriminate].
      apply andb_true_iff in Eid as [E8 Eid]. apply Nat.eqb_eq in E8.
      pose proof (ci_prefix_lower _ _ Eid E8) as Hlw.
      assert (Ht1 : Forall (fun b => is_tchar b = true) u1) by (apply (tchar_of_lower _ _ Hlw); vm_compute; repeat constructor).
      injection H as <- <-. split; [exact (no_quote _ _ Ht1 Hna2)|].
      right. split; [reflexivity|]. rewrite (coding_name_keep _ _ _ _ Ht1 Hna2 Ej), Hlw. exact lower_identity_ne.
Qed.

Lemma split_first_some c u p u' : split_first c u = Some (p, u') ->
  Forall (fun b => byte_eqb b c = false) p /\ u = p ++ c :: u'.
Proof.
  revert p u'. induction u as [|b u IH]; intros p u' H; cbn [split_first] in H; [discriminate|].
  destruct (byte_eqb b c) eqn:E.
  - injection H as <- <-. apply byte_eqb_eq in E. subst. split; [constructor|reflexivity].
  - destruct (split_first c u) as [[l r]|] eqn:Es; [|discriminate]. injection H as <- <-.
    destruct (IH _ _ eq_refl) as [Hf ->]. split; [constructor; auto|reflexivity].
Qed.

Lemma split_first_none c u : split_first c u = None -> Forall (fun b => byte_eqb b c = false) u.
Proof.
  induction u as [|b u IH]; intros H; cbn [split_first] in H; [constructor|].
  destruct (byte_eqb b c) eqn:E; [discriminate|]. destruct (split_first c u) as [[l r]|]; [discriminate|].
  constructor; auto.
Qed.

Lemma split_on_piece p u' : Forall (fun b => byte_eqb b COMMA = false) p ->
  split_on COMMA (p ++ COMMA :: u') = p :: split_on COMMA u'.
Proof.
  induction 1 as [|b p Hb _ IH]; [cbn; reflexivity|].
  cbn [app]. rewrite (SpRun.split_on_cons _ _ _ Hb), IH. reflexivity.
Qed.

Lemma ltrim_cases p : (ltrim p = [] /\ Forall (fun b => is_sp_htab b = true) p) \/
  exists w c q', ltrim p = c :: q' /\ p = w ++ c :: q' /\ Forall (fun b => is_sp_htab b = true) w /\ is_sp_htab c = false.
Proof.
  induction p as [|b p IH]; [left; split; [reflexivity|constructor]|]. cbn [ltrim].
  destruct (is_sp_htab b) eqn:Eb.
  - destruct IH as [[E H]|(w & c & q' & E & Ep & Hw & Hc)].
    + left. split; [exact E|constructor; auto].
    + right. exists (b :: w), c, q'. split; [exact E|]. rewrite Ep. split; [reflexivity|]. split; [constructor; auto|exact Hc].
  - right. exists [], b, p. split; [reflexivity|]. split; [reflexivity|]. split; [constructor|exact Eb].
Qed.

Lemma blanks_bc w : Forall (fun b => is_sp_htab b = true) w -> Forall (fun b => isblank b || byte_eqb b COMMA = true) w.
Proof. intros H. eapply Forall_impl; [|exact H]. intros b Hb. unfold isblank. rewrite Hb. reflexivity. Qed.

Lemma blanks_no_quote w : Forall (fun b => is_sp_htab b = true) w -> ~ In x22 w.
Proof. intros H Hi. pose proof (proj1 (Forall_forall _ _) H _ Hi). cbv beta in H0. discriminate. Qed.

Lemma trim_blanks w : Forall (fun b => is_sp_htab b = true) w -> trim w = [].
Proof.
  intros H. unfold trim. replace (ltrim w) with (@nil byte); [reflexivity|].
  induction H as [|b w Hb _ IH]; [reflexivity|]. cbn [ltrim]. rewrite Hb. exact IH.
Qed.

Definition chunk_in (ps : list bytes) : bool :=
  existsb (fun p => bytes_eqb s_chunked (coding_name (trim p))) ps.

Lemma set_chunk_twice h : set_chunk (set_chunk h) = set_chunk h. Proof. reflexivity. Qed.

Theorem te_value L : forall u, length u <= L -> forall fuel hc h h' t, na t -> nc t -> length u < fuel ->
  te_loop fuel (u ++ t) hc h = Some h' ->
  ~ In x22 u /\ h' = if chunk_in (split_on COMMA u) then set_chunk h else h.
Proof.
  induction L as [|L IHL]; intros u Hu fuel hc h h' t Hna Hnc Hf H.
  - destruct u; [|cbn in Hu; lia]. destruct fuel as [|f]; [lia|].
    cbn [app] in H. rewrite (na_nc_tail f t hc h Hna Hnc) in H. injection H as <-. split; [intros []|reflexivity].
  - destruct fuel as [|f]; [lia|].
    destruct (split_first COMMA u) as [[p u']|] eqn:Es.
    + destruct (split_first_some _ _ _ _ Es) as [Hp ->].
      rewrite (split_on_piece p u' Hp). unfold chunk_in. cbn [existsb]. fold (chunk_in (split_on COMMA u')).
      rewrite length_app in Hu, Hf. cbn [length] in Hu, Hf.
      destruct (ltrim_cases p) as [[Et Hw]|(w & c & q' & Et & Ep & Hw & Hc)].
      * (* a piece of blanks *)
        rewrite (trim_blanks p Hw). cbn [coding_name lower span map bytes_eqb s_chunked orb].
        rewrite <- app_assoc in H. cbn [app] in H.
        rewrite (te_loop_skip f _ (u' ++ t)) in H.
        2:{ replace (p ++ COMMA :: u' ++ t) with ((p ++ [COMMA]) ++ u' ++ t) by (rewrite <- app_assoc; reflexivity).
            apply skip_bc_app. apply Forall_app. split; [exact (blanks_bc p Hw)|]. constructor; [reflexivity|constructor]. }
        destruct (IHL u' ltac:(lia) (S f) hc h h' t Hna Hnc ltac:(lia) H) as [Hq ->].
        split; [|reflexivity].
        intros Hi. apply in_app_or in Hi as [Hi|[Hi|Hi]]; [exact (blanks_no_quote p Hw Hi)|discriminate|exact (Hq Hi)].
      * (* a piece with a name *)
        assert (Hnq : Forall (fun b => not_comma b = true) (c :: q')).
        { rewrite Ep in Hp. apply Forall_app in Hp as [_ Hp]. eapply Forall_impl; [|exact Hp].
          intros b Hb. unfold not_comma. rewrite Hb. reflexivity. }
        assert (Hcc : byte_eqb c COMMA = false) by (inversion Hnq; subst; unfold not_comma in H2; apply negb_true_iff in H2; exact H2).
        rewrite te_loop_unfold in H.
        replace ((p ++ COMMA :: u') ++ t) with (w ++ (c :: q') ++ COMMA :: u' ++ t) in H
          by (rewrite Ep, <- !app_assoc; reflexivity).
        rewrite (skip_bc_app w _ (blanks_bc w Hw)) in H. cbn [app] in H.
        rewrite (skip_bc_stop c _ ltac:(unfold isblank; exact Hc) Hcc) in H.
        change (c :: q' ++ COMMA :: u' ++ t) with ((c :: q') ++ COMMA :: u' ++ t) in H.
        rewrite (span_app not_comma (c :: q') (COMMA :: u' ++ t) Hnq eq_refl) in H.
        destruct (tstep (c :: q') hc h) as [[h1 hc1]|] eqn:Ets; [|discriminate].
        rewrite <- (app_nil_r (c :: q')) in Ets.
        destruct (tstep_class _ _ _ _ _ _ (Forall_nil _) Ets) as [Hq1 Hcl].
        destruct (IHL (COMMA :: u') ltac:(cbn [length]; rewrite Ep, length_app in Hu; cbn [length] in Hu; lia)
                    f hc1 h1 h' t Hna Hnc ltac:(cbn [length]; rewrite Ep, length_app in Hf; cbn [length] in Hf; lia) H) as [Hq2 Eh].
        cbn [split_on byte_eqb] in Eh. rewrite (proj2 (byte_eqb_eq COMMA COMMA) eq_refl) in Eh.
        unfold chunk_in in Eh. cbn [existsb] in Eh. fold (chunk_in (split_on COMMA u')) in Eh.
        rewrite (trim_blanks [] (Forall_nil _)) in Eh. cbn [coding_name lower span map bytes_eqb s_chunked orb] in Eh.
        assert (Etp : trim p = rtrim (c :: q')) by (unfold trim; rewrite Et; reflexivity).
        rewrite Etp. split.
        -- intros Hi. apply in_app_or in Hi as [Hi|[Hi|Hi]].
           ++ rewrite Ep in Hi. apply in_app_or in Hi as [Hi|Hi]; [exact (blanks_no_quote w Hw Hi)|exact (Hq1 Hi)].
           ++ discriminate.
           ++ apply Hq2. right. exact Hi.
        -- destruct Hcl as [(-> & -> & ->)|(-> & ->)]; cbn [orb]; rewrite Eh; [destruct (chunk_in _); reflexivity|reflexivity].
    + apply split_first_none in Es. rewrite (HapReq.split_on_none _ _ Es).
      unfold chunk_in. cbn [existsb]. rewrite orb_false_r.
      destruct (ltrim_cases u) as [[Et Hw]|(w & c & q' & Et & Ep & Hw & Hc)].
      * rewrite (trim_blanks u Hw). rewrite (te_loop_skip f _ t) in H by (apply skip_bc_app, blanks_bc, Hw).
        rewrite (na_nc_tail f t hc h Hna Hnc) in H. injection H as <-. split; [exact (blanks_no_quote u Hw)|reflexivity].
      * assert (Hnq : Forall (fun b => not_comma b = true) ((c :: q') ++ t)).
        { apply Forall_app. split.
          - rewrite Ep in Es. apply Forall_app in Es as [_ Es]. eapply Forall_impl; [|exact Es].
            intros b Hb. unfold not_comma. rewrite Hb. reflexivity.
          - eapply Forall_impl; [|exact Hnc]. intros b Hb. unfold not_comma. rewrite Hb. reflexivity. }
        assert (Hcc : byte_eqb c COMMA = false) by (inversion Hnq; subst; unfold not_comma in H2; apply negb_true_iff in H2; exact H2).
        rewrite te_loop_unfold in H.
        replace (u ++ t) with (w ++ (c :: q') ++ t) in H by (rewrite Ep, <- !app_assoc; reflexivity).
        rewrite (skip_bc_app w _ (blanks_bc w Hw)) in H. cbn [app] in H.
        rewrite (skip_bc_stop c _ ltac:(unfold isblank; exact Hc) Hcc) in H.
        change (c :: q' ++ t) with ((c :: q') ++ t) in H.
        rewrite (CurlChunkAgree.span_all _ _ Hnq) in H.
        destruct (tstep ((c :: q') ++ t) hc h) as [[h1 hc1]|] eqn:Ets; [|discriminate]. injection H as <-.
        destruct (tstep_class _ _ _ _ _ _ Hna Ets) as [Hq1 Hcl].
        assert (Etp : trim u = rtrim (c :: q')) by (unfold trim; rewrite Et; reflexivity).
        rewrite Etp. split.
        -- intros Hi. rewrite Ep in Hi. apply in_app_or in Hi as [Hi|Hi]; [exact (blanks_no_quote w Hw Hi)|exact (Hq1 Hi)].
        -- destruct Hcl as [(-> & _ & ->)|(-> & ->)]; reflexivity.
Qed.

Lemma split_list_noquote u : ~ In x22 u -> split_list_aux false false u = split_on COMMA u.
Proof.
  induction u as [|b u IH]; intros Hq; [reflexivity|]. cbn [split_list_aux split_on].
  assert (Hb : byte_eqb b x22 = false) by (destruct (byte_eqb b x22) eqn:E; [apply byte_eqb_eq in E; subst; exfalso; apply Hq; left; reflexivity|reflexivity]).
  rewrite Hb, IH by (intros Hi; apply Hq; right; exact Hi).
  destruct (byte_eqb b COMMA); [reflexivity|]. destruct (split_on COMMA u); reflexivity.
Qed.

Lemma chunk_in_elems ps : existsb (bytes_eqb s_chunked) (map coding_name (filter (fun u => negb (is_nil u)) (map trim ps))) = chunk_in ps.
Proof.
  induction ps as [|p ps IH]; [reflexivity|]. unfold chunk_in in *. cbn [map filter existsb].
  destruct (trim p) as [|b r]; cbn [is_nil negb]; [exact IH|]. cbn [map existsb]. rewrite IH. reflexivity.
Qed.

Lemma trim_decomp p : exists w1 w2, p = w1 ++ trim p ++ w2 /\
  Forall (fun b => is_sp_htab b = true) w1 /\ Forall (fun b => is_sp_htab b = true) w2.
Proof.
  destruct (ltrim_split p) as (w1 & E1 & H1). destruct (rtrim_split (ltrim p)) as (w2 & E2 & H2).
  exists w1, w2. split; [|auto]. unfold trim. rewrite <- E2. exact E1.
Qed.

Lemma blanks_na w : Forall (fun b => is_sp_htab b = true) w -> na w.
Proof. intros H. eapply Forall_impl; [|exact H]. intros b Hb. destruct b; first [discriminate Hb | reflexivity]. Qed.
Lemma blanks_nc w : Forall (fun b => is_sp_htab b = true) w -> nc w.
Proof. intros H. eapply Forall_impl; [|exact H]. intros b Hb. destruct b; first [discriminate Hb | reflexivity]. Qed.

Lemma eol_na e : (e = [] \/ e = [CR]) -> na (e ++ [LF]) /\ nc (e ++ [LF]).
Proof. intros [-> | ->]; split; repeat constructor. Qed.

(** A Transfer-Encoding line: curl adds its chunked decoder exactly when
    a list element of the field value has coding name "chunked". *)
Theorem te_line r e fuel h h' : (e = [] \/ e = [CR]) -> length r < fuel ->
  te_loop fuel (r ++ e ++ [LF]) false h = Some h' ->
  h' = if existsb (bytes_eqb s_chunked) (map coding_name (list_elems [trim r])) then set_chunk h else h.
Proof.
  intros He Hf H. destruct (trim_decomp r) as (w1 & w2 & Er & H1 & H2).
  destruct fuel as [|f]; [lia|].
  rewrite Er, <- !app_assoc in H. rewrite (te_loop_skip f _ (trim r ++ w2 ++ e ++ [LF])) in H by (apply skip_bc_app, blanks_bc, H1).
  destruct (eol_na e He) as [Hna Hnc].
  assert (Hlen : length (trim r) < S f) by (rewrite Er, !length_app in Hf; lia).
  destruct (te_value (length (trim r)) (trim r) (le_n _) (S f) false h h' (w2 ++ e ++ [LF])
              ltac:(apply Forall_app; split; [apply blanks_na, H2|exact Hna])
              ltac:(apply Forall_app; split; [apply blanks_nc, H2|exact Hnc]) Hlen H) as [Hq ->].
  unfold list_elems. cbn [flat_map]. rewrite app_nil_r. unfold split_list. rewrite (split_list_noquote _ Hq), chunk_in_elems.
  reflexivity.
Qed.

(** ** Content-Length: [cl_loop] against [cl_elems] *)

Lemma digit_cl : alpha_ok isdigit content_length = true. Proof. vm_compute. reflexivity. Qed.

Lemma cl_shape d : matches content_length d -> d <> [] /\ Forall (fun b => isdigit b = true) d.
Proof.
  intros H. split; [|exact (alpha_ok_sound _ _ _ digit_cl H)].
  destruct (plus_charclass _ _ (eq_refl : charclass DIGIT = true) H) as [Hn _]. exact Hn.
Qed.

Lemma digits_value_dec d : Forall (fun b => isdigit b = true) d -> digits_value 10 d = N.of_nat (decimal_value d).
Proof.
  intros Hd. unfold digits_value, decimal_value.
  assert (G : forall acc, fold_left (fun acc b => (acc * 10 + hexval b)%N) d (N.of_nat acc) =
                          N.of_nat (fold_left (fun acc b => acc * 10 + (bnat b - 48)) d acc)).
  { induction Hd as [|b d Hb _ IH]; intros acc; [reflexivity|]. cbn [fold_left].
    replace ((N.of_nat acc * 10 + hexval b)%N) with (N.of_nat (acc * 10 + (bnat b - 48))); [apply IH|].
    unfold isdigit in Hb. apply andb_true_iff in Hb as [H1 H2]. apply Nat.leb_le in H1, H2.
    unfold hexval. replace (bnat b <=? 57) with true by (symmetry; apply Nat.leb_le; exact H2). lia. }
  exact (G 0).
Qed.

Lemma drop_blanks_app w y : Forall (fun b => is_sp_htab b = true) w -> drop_blanks (w ++ y) = drop_blanks y.
Proof. induction 1 as [|b w Hb _ IH]; [reflexivity|]. cbn [app drop_blanks]. unfold isblank. rewrite Hb. exact IH. Qed.

Lemma digit_not_blank b : isdigit b = true -> isblank b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Definition cl_tail (t : bytes) : Prop :=
  exists w b t', t = w ++ b :: t' /\ Forall (fun b => is_sp_htab b = true) w /\ isnewline b = true.

Lemma cl_piece d w2 rest h k f :
  d <> [] -> Forall (fun b => isdigit b = true) d -> decimal_value d = k -> (N.of_nat k <= OFF_T_MAX)%N ->
  Forall (fun b => is_sp_htab b = true) w2 ->
  (match w2 ++ rest with [] => True | b :: _ => isdigit b = false end) ->
  (h_size h = None \/ h_size h = Some (N.of_nat k)) ->
  cl_loop (S f) (d ++ w2 ++ rest) h =
    match drop_blanks rest with
    | b :: v4 => if byte_eqb b COMMA then cl_loop f v4 (set_size h (N.of_nat k))
                 else if isnewline b then Some (set_size h (N.of_nat k)) else None
    | [] => None
    end.
Proof.
  intros Hne Hd Hk Hmax Hw2 Hhd Hs. cbn [cl_loop]. unfold str_numblanks.
  destruct d as [|c d']; [congruence|]. cbn [app drop_blanks]. inversion Hd as [|? ? Hc Hd']; subst.
  rewrite (digit_not_blank c Hc). change (c :: d' ++ w2 ++ rest) with ((c :: d') ++ w2 ++ rest).
  unfold str_num_base. rewrite (span_app (digit_ok 10) (c :: d') (w2 ++ rest)).
  2:{ exact Hd. }
  2:{ destruct (w2 ++ rest) as [|b r]; [exact I|]. exact Hhd. }
  rewrite (digits_value_dec _ Hd). replace (OFF_T_MAX <? N.of_nat (decimal_value (c :: d')))%N with false
    by (symmetry; apply N.ltb_ge; exact Hmax).
  replace (match h_size h with None => true | Some k0 => (k0 =? N.of_nat (decimal_value (c :: d')))%N end) with true
    by (destruct Hs as [-> | ->]; [reflexivity|symmetry; apply N.eqb_refl]).
  rewrite (drop_blanks_app w2 rest Hw2). reflexivity.
Qed.

Definition nonnil (u : bytes) : bool := negb (is_nil u).

Lemma str_numblanks_nonum w b y : Forall (fun b => is_sp_htab b = true) w -> isdigit b = false -> isblank b = false ->
  str_numblanks (w ++ b :: y) = NumNoNum.
Proof.
  intros Hw Hd Hb. unfold str_numblanks. rewrite (drop_blanks_app w _ Hw). cbn [drop_blanks]. rewrite Hb.
  unfold str_num_base. cbn [span]. change (digit_ok 10 b) with (isdigit b). rewrite Hd. reflexivity.
Qed.

Lemma newline_facts b : isnewline b = true -> isdigit b = false /\ isblank b = false /\ byte_eqb b COMMA = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | repeat split]. Qed.

Theorem cl_value L : forall u, length u <= L -> forall fuel h h' t k, cl_tail t ->
  Forall (matches content_length) (filter nonnil (map trim (split_on COMMA u))) ->
  Forall (fun e => decimal_value e = k) (filter nonnil (map trim (split_on COMMA u))) ->
  (N.of_nat k <= OFF_T_MAX)%N ->
  (h_size h = None \/ h_size h = Some (N.of_nat k)) -> length u < fuel ->
  cl_loop fuel (u ++ t) h = Some h' -> h' = set_size h (N.of_nat k).
Proof.
  induction L as [|L IHL]; intros u Hu fuel h h' t k Ht Hm Hv Hmax Hs Hf H.
  - destruct u; [|cbn in Hu; lia]. destruct fuel as [|f]; [lia|].
    destruct Ht as (w & b & t' & -> & Hw & Hb). destruct (newline_facts b Hb) as (Hd & Hbl & _).
    cbn [app cl_loop] in H. rewrite (str_numblanks_nonum w b t' Hw Hd Hbl) in H. discriminate.
  - destruct fuel as [|f]; [lia|].
    destruct (split_first COMMA u) as [[p u']|] eqn:Es.
    + destruct (split_first_some _ _ _ _ Es) as [Hp ->].
      rewrite (split_on_piece p u' Hp) in Hm, Hv. cbn [map filter] in Hm, Hv.
      destruct (trim_decomp p) as (w1 & w2 & Ep & H1 & H2). remember (trim p) as d eqn:Ed. clear Ed.
      unfold nonnil in Hm, Hv. destruct d as [|c d'] eqn:Ed'; cbn [is_nil negb] in Hm, Hv.
      * (* an empty piece: curl finds no number *)
        exfalso. cbn [app] in Ep.
        replace ((p ++ COMMA :: u') ++ t) with ((w1 ++ w2) ++ COMMA :: u' ++ t) in H by (rewrite Ep, <- !app_assoc; reflexivity).
        cbn [cl_loop] in H. rewrite (str_numblanks_nonum (w1 ++ w2) COMMA (u' ++ t)) in H by (try (apply Forall_app; auto); reflexivity).
        discriminate.
      * pose proof (Forall_inv Hm) as Hm1. pose proof (Forall_inv_tail Hm) as Hm2.
        pose proof (Forall_inv Hv) as Hv1. pose proof (Forall_inv_tail Hv) as Hv2.
        destruct (cl_shape _ Hm1) as [Hne Hd].
        replace ((p ++ COMMA :: u') ++ t) with (w1 ++ (c :: d') ++ w2 ++ COMMA :: u' ++ t) in H
          by (rewrite Ep; rewrite <- !app_assoc; reflexivity).
        assert (E1 : cl_loop (S f) (w1 ++ (c :: d') ++ w2 ++ COMMA :: u' ++ t) h = cl_loop (S f) ((c :: d') ++ w2 ++ COMMA :: u' ++ t) h).
        { cbn [cl_loop]. unfold str_numblanks. rewrite (drop_blanks_app w1 _ H1). reflexivity. }
        rewrite E1, (cl_piece _ _ _ h k f Hne Hd Hv1 Hmax H2) in H by
          (try (destruct w2 as [|b w2']; [reflexivity|inversion H2; subst; destruct b; first [discriminate | reflexivity]]); exact Hs).
        cbn [drop_blanks isblank] in H. replace (is_sp_htab COMMA) with false in H by reflexivity.
        replace (byte_eqb COMMA COMMA) with true in H by reflexivity.
        destruct f as [|f']; [discriminate|].
        assert (Hl : length u' < S f') by (rewrite length_app in Hf; cbn [length] in Hf; rewrite Ep, !length_app in Hf; cbn [length] in Hf; lia).
        exact (IHL u' ltac:(rewrite length_app in Hu; cbn [length] in Hu; lia) (S f')
                 (set_size h (N.of_nat k)) h' t k Ht Hm2 Hv2 Hmax
                 (or_intror eq_refl) Hl H).
    + apply split_first_none in Es. rewrite (HapReq.split_on_none _ _ Es) in Hm, Hv. cbn [map filter] in Hm, Hv.
      destruct (trim_decomp u) as (w1 & w2 & Ep & H1 & H2). remember (trim u) as d eqn:Ed. clear Ed.
      destruct Ht as (w & b & t' & -> & Hw & Hb). destruct (newline_facts b Hb) as (Hbd & Hbl & Hbc).
      unfold nonnil in Hm, Hv. destruct d as [|c d'] eqn:Ed'; cbn [is_nil negb] in Hm, Hv.
      * exfalso. cbn [app] in Ep.
        replace (u ++ w ++ b :: t') with ((w1 ++ w2 ++ w) ++ b :: t') in H by (rewrite Ep, <- !app_assoc; reflexivity).
        cbn [cl_loop] in H. rewrite (str_numblanks_nonum (w1 ++ w2 ++ w) b t') in H by (try (apply Forall_app; split; [|apply Forall_app]; auto); assumption).
        discriminate.
      * pose proof (Forall_inv Hm) as Hm1. pose proof (Forall_inv Hv) as Hv1. cbv beta in Hv1.
        destruct (cl_shape _ Hm1) as [Hne Hd].
        replace (u ++ w ++ b :: t') with (w1 ++ (c :: d') ++ w2 ++ w ++ b :: t') in H
          by (rewrite Ep; rewrite <- !app_assoc; reflexivity).
        assert (E1 : cl_loop (S f) (w1 ++ (c :: d') ++ w2 ++ w ++ b :: t') h = cl_loop (S f) ((c :: d') ++ w2 ++ w ++ b :: t') h).
        { cbn [cl_loop]. unfold str_numblanks. rewrite (drop_blanks_app w1 _ H1). reflexivity. }
        rewrite E1, (cl_piece _ _ _ h k f Hne Hd Hv1 Hmax H2) in H.
        2:{ destruct w2 as [|c2 w2']; [destruct w as [|c2 w']; [exact Hbd|inversion Hw; subst; destruct c2; first [discriminate | reflexivity]]|].
            inversion H2; subst. destruct c2; first [discriminate | reflexivity]. }
        2:{ exact Hs. }
        rewrite (drop_blanks_app w _ Hw) in H.
        replace (drop_blanks (b :: t')) with (b :: t') in H by (cbn [drop_blanks]; rewrite Hbl; reflexivity).
        rewrite Hbc, Hb in H. injection H as <-. reflexivity.
Qed.

(** ** Field names as curl compares them *)

Lemma lower_colon b : byte_eqb (lower_byte b) COLON = byte_eqb b COLON.
Proof. destruct b; reflexivity. Qed.

Lemma byte_eqb_sym a b : byte_eqb a b = byte_eqb b a.
Proof.
  destruct (byte_eqb a b) eqn:E; destruct (byte_eqb b a) eqn:E'; auto.
  - apply byte_eqb_eq in E. rewrite E in E'. rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in E'. discriminate.
  - apply byte_eqb_eq in E'. rewrite E' in E. rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in E. discriminate.
Qed.

Lemma ci_prefix_name w : forall n rest, forallb (fun b => negb (byte_eqb b COLON)) w = true ->
  Forall (fun b => HapReq.colf b = true) n ->
  ci_prefix (w ++ [COLON]) (n ++ COLON :: rest) = bytes_eqb (lower n) (lower w).
Proof.
  induction w as [|c w IH]; intros n rest Hw Hn; destruct n as [|a n']; cbn [app ci_prefix lower map bytes_eqb].
  - unfold ci_eqb. rewrite (proj2 (byte_eqb_eq _ _) eq_refl). reflexivity.
  - inversion Hn as [|? ? Ha _]; subst. unfold HapReq.colf in Ha. unfold ci_eqb.
    replace (lower_byte COLON) with COLON by reflexivity. rewrite byte_eqb_sym, lower_colon.
    apply negb_true_iff in Ha. rewrite Ha. reflexivity.
  - cbn [forallb] in Hw. apply andb_true_iff in Hw as [Hc _]. apply negb_true_iff in Hc.
    unfold ci_eqb. replace (lower_byte COLON) with COLON by reflexivity. rewrite lower_colon, Hc. reflexivity.
  - cbn [forallb] in Hw. apply andb_true_iff in Hw as [_ Hw]. inversion Hn as [|? ? _ Hn']; subst.
    unfold ci_eqb. rewrite (IH n' rest Hw Hn'), byte_eqb_sym. reflexivity.
Qed.

Definition w_cl : bytes := firstn 14 s_content_length_c.
Definition w_te : bytes := firstn 17 s_transfer_encoding_c.
Definition w_ct : bytes := firstn 12 s_content_type_c.
Definition w_co : bytes := firstn 10 s_connection_c.

Lemma w_facts :
  s_content_length_c = w_cl ++ [COLON] /\ s_transfer_encoding_c = w_te ++ [COLON] /\
  s_content_type_c = w_ct ++ [COLON] /\ s_connection_c = w_co ++ [COLON] /\
  lower w_cl = s_content_length /\ lower w_te = s_transfer_encoding /\
  forallb (fun b => negb (byte_eqb b COLON)) w_cl = true /\ forallb (fun b => negb (byte_eqb b COLON)) w_te = true /\
  forallb (fun b => negb (byte_eqb b COLON)) w_ct = true /\ forallb (fun b => negb (byte_eqb b COLON)) w_co = true /\
  bytes_eqb s_content_length (lower w_ct) = false /\ bytes_eqb s_content_length (lower w_co) = false /\
  bytes_eqb s_transfer_encoding (lower w_ct) = false /\ bytes_eqb s_transfer_encoding (lower w_co) = false /\
  bytes_eqb s_transfer_encoding s_content_length = false.
Proof. vm_compute. repeat split. Qed.


Lemma ci_cl n rest : Forall (fun b => HapReq.colf b = true) n ->
  ci_prefix s_content_length_c (n ++ COLON :: rest) = bytes_eqb (lower n) s_content_length.
Proof.
  intros Hn. destruct w_facts as (E & _ & _ & _ & L & _ & C & _).
  rewrite E, (ci_prefix_name _ _ _ C Hn), L. reflexivity.
Qed.

Lemma ci_te n rest : Forall (fun b => HapReq.colf b = true) n ->
  ci_prefix s_transfer_encoding_c (n ++ COLON :: rest) = bytes_eqb (lower n) s_transfer_encoding.
Proof.
  intros Hn. destruct w_facts as (_ & E & _ & _ & _ & L & _ & C & _).
  rewrite E, (ci_prefix_name _ _ _ C Hn), L. reflexivity.
Qed.

Lemma ci_ct n rest : Forall (fun b => HapReq.colf b = true) n ->
  ci_prefix s_content_type_c (n ++ COLON :: rest) = bytes_eqb (lower n) (lower w_ct).
Proof.
  intros Hn. destruct w_facts as (_ & _ & E & _ & _ & _ & _ & _ & C & _).
  rewrite E, (ci_prefix_name _ _ _ C Hn). reflexivity.
Qed.

Lemma ci_co n rest : Forall (fun b => HapReq.colf b = true) n ->
  ci_prefix s_connection_c (n ++ COLON :: rest) = bytes_eqb (lower n) (lower w_co).
Proof.
  intros Hn. destruct w_facts as (_ & _ & _ & E & _ & _ & _ & _ & _ & C & _).
  rewrite E, (ci_prefix_name _ _ _ C Hn). reflexivity.
Qed.

Lemma lower_head a n' s c s' : lower (a :: n') = s -> s = c :: s' -> lower_byte a = c.
Proof. intros <- E. injection E as E _. exact E. Qed.

Definition preserves (h h' : hst) : Prop :=
  h_size h' = h_size h /\ h_chunk h' = h_chunk h /\ h_ignore_cl h' = h_ignore_cl h.

Lemma line_other ver code head h n rest h' : Forall (fun b => HapReq.colf b = true) n ->
  bytes_eqb (lower n) s_content_length = false -> bytes_eqb (lower n) s_transfer_encoding = false ->
  interp_line ver code head h (n ++ COLON :: rest) = Some h' -> preserves h h'.
Proof.
  intros Hn Hcl Hte. unfold interp_line, conn_says.
  rewrite (ci_cl n rest Hn), (ci_te n rest Hn), Hcl, Hte, !andb_false_r.
  destruct (n ++ COLON :: rest) as [|b z]; [intros H; injection H as <-; repeat split|].
  repeat match goal with |- context[if ?c then _ else _] => destruct c end;
    intros H; injection H as <-; repeat split.
Qed.

Lemma line_cl ver code head h n rest h' : Forall (fun b => HapReq.colf b = true) n ->
  bytes_eqb (lower n) s_content_length = true ->
  interp_line ver code head h (n ++ COLON :: rest) = Some h' ->
  if negb (bodyless code) && negb (h_ignore_cl h) then cl_loop (length (n ++ COLON :: rest)) rest h = Some h'
  else h' = h.
Proof.
  intros Hn Hcl. apply bytes_eqb_eq in Hcl.
  destruct w_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ect & Eco & _).
  unfold interp_line, conn_says.
  rewrite (ci_cl n rest Hn), (ci_ct n rest Hn), (ci_co n rest Hn), Hcl, Ect, Eco, (proj2 (bytes_eqb_eq _ _) eq_refl).
  rewrite !andb_false_r, andb_true_r.
  assert (Hs : skipn (length s_content_length_c) (n ++ COLON :: rest) = rest).
  { replace (length s_content_length_c) with (length n + 1) by (rewrite <- (length_map lower_byte n); fold (lower n); rewrite Hcl; reflexivity).
    rewrite skipn_app, skipn_all2 by lia. replace (length n + 1 - length n) with 1 by lia. reflexivity. }
  rewrite Hs.
  destruct n as [|a n']; [discriminate Hcl|].
  pose proof (lower_head a n' _ _ _ Hcl eq_refl) as Ha. cbn [app].
  replace (ci_eqb a x63) with true by (unfold ci_eqb; rewrite Ha; reflexivity).
  destruct (negb (bodyless code) && negb (h_ignore_cl h)); [auto|].
  destruct (_ && _); intros H; injection H as <-; reflexivity.
Qed.

Lemma line_te ver code head h n rest h' : Forall (fun b => HapReq.colf b = true) n ->
  bytes_eqb (lower n) s_transfer_encoding = true ->
  interp_line ver code head h (n ++ COLON :: rest) = Some h' ->
  if negb (bodyless code) && negb head && negb (code =? 304) then
    exists h'', te_loop (length (n ++ COLON :: rest)) rest false h = Some h'' /\
                h' = if h_chunk h'' then h'' else set_te_close h''
  else h' = h.
Proof.
  intros Hn Hte. apply bytes_eqb_eq in Hte.
  unfold interp_line.
  rewrite (ci_te n rest Hn), Hte, (proj2 (bytes_eqb_eq _ _) eq_refl), andb_true_r.
  assert (Hs : skipn (length s_transfer_encoding_c) (n ++ COLON :: rest) = rest).
  { replace (length s_transfer_encoding_c) with (length n + 1) by (rewrite <- (length_map lower_byte n); fold (lower n); rewrite Hte; reflexivity).
    rewrite skipn_app, skipn_all2 by lia. replace (length n + 1 - length n) with 1 by lia. reflexivity. }
  rewrite Hs.
  destruct n as [|a n']; [discriminate Hte|].
  pose proof (lower_head a n' _ _ _ Hte eq_refl) as Ha. cbn [app].
  replace (ci_eqb a x63) with false by (unfold ci_eqb; rewrite Ha; reflexivity).
  replace (ci_eqb a x74) with true by (unfold ci_eqb; rewrite Ha; reflexivity).
  destruct (negb (bodyless code) && negb head && negb (code =? 304)).
  - destruct (te_loop _ rest false h) as [h''|]; [|discriminate]. intros H; injection H as <-. eexists; split; reflexivity.
  - intros H; injection H as <-. reflexivity.
Qed.

(** ** The header section, line by line *)

Lemma cl_loop_pres fuel : forall v h h', cl_loop fuel v h = Some h' ->
  h_chunk h' = h_chunk h /\ h_ignore_cl h' = h_ignore_cl h.
Proof.
  induction fuel as [|f IH]; intros v h h' H; [discriminate|]. cbn [cl_loop] in H.
  destruct (str_numblanks v) as [n v2| |]; [|discriminate|injection H as <-; auto].
  destruct (match h_size h with None => true | Some k => (k =? n)%N end); [|discriminate].
  destruct (drop_blanks v2) as [|b v4]; [discriminate|].
  destruct (byte_eqb b COMMA); [apply IH in H; exact H|].
  destruct (isnewline b); [injection H as <-; auto|discriminate].
Qed.

Lemma field_values_cons' nm n v fs :
  field_values nm ((n, v) :: fs) = if bytes_eqb (lower n) nm then v :: field_values nm fs else field_values nm fs.
Proof. exact (NgxRespAgree.field_values_cons nm n v fs). Qed.

Lemma list_elems_cons v vs : list_elems (v :: vs) = list_elems [v] ++ list_elems vs.
Proof. unfold list_elems. simpl flat_map. rewrite app_nil_r, !map_app, filter_app. reflexivity. Qed.

Lemma cl_elems_cons v vs : cl_elems (v :: vs) = cl_elems [v] ++ cl_elems vs.
Proof. unfold cl_elems, cl_pieces. simpl flat_map. rewrite app_nil_r, map_app, filter_app. reflexivity. Qed.

Lemma crel_line l n v : crel l (n, v) -> exists r e, l ++ [LF] = n ++ COLON :: (r ++ e ++ [LF]) /\
  (e = [] \/ e = [CR]) /\ v = trim r /\ Forall (fun b => HapReq.colf b = true) n.
Proof.
  intros (n' & r & e & El & He & Ef & Hn & _ & _). injection Ef as -> ->.
  exists r, e. split; [rewrite El, <- app_assoc; cbn [app]; rewrite <- app_assoc; reflexivity|]. split; [exact He|]. split; [reflexivity|].
  exact (alpha_ok_sound _ _ _ HapReq.colf_name Hn).
Qed.

Definition tnames (vs : list bytes) : list bytes := map coding_name (list_elems vs).
Definition has_chunked (vs : list bytes) : bool := existsb (bytes_eqb s_chunked) (tnames vs).

Lemma has_chunked_cons v vs : has_chunked (v :: vs) = has_chunked [v] || has_chunked vs.
Proof. unfold has_chunked, tnames. rewrite list_elems_cons, map_app, existsb_app. reflexivity. Qed.

Lemma step_bodyless ver code head h l f h1 : crel l f -> bodyless code = true ->
  interp_line ver code head h (l ++ [LF]) = Some h1 -> preserves h h1.
Proof.
  destruct f as [n v]. intros Hc Hb. destruct (crel_line _ _ _ Hc) as (r & e & -> & _ & _ & Hn).
  destruct (bytes_eqb (lower n) s_content_length) eqn:Ecl.
  - intros H. pose proof (line_cl _ _ _ _ _ _ _ Hn Ecl H) as H'. rewrite Hb in H'. cbn [negb andb] in H'. subst. repeat split.
  - destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:Ete.
    + intros H. pose proof (line_te _ _ _ _ _ _ _ Hn Ete H) as H'. rewrite Hb in H'. cbn [negb andb] in H'. subst. repeat split.
    + exact (line_other _ _ _ _ _ _ _ Hn Ecl Ete).
Qed.

Lemma interp_bodyless ver code head ls fs : Forall2 crel ls fs -> bodyless code = true ->
  forall h h', interp ver code head h ls = Some h' -> preserves h h'.
Proof.
  induction 1 as [|l f ls fs Hc _ IH]; intros Hb h h' H; cbn [interp] in H; [injection H as <-; repeat split|].
  destruct (interp_line ver code head h (l ++ [LF])) as [h1|] eqn:E1; [|discriminate].
  destruct (step_bodyless _ _ _ _ _ _ _ Hc Hb E1) as (E2 & E3 & E4).
  destruct (IH Hb _ _ H) as (E5 & E6 & E7). unfold preserves. rewrite E5, E6, E7. auto.
Qed.

Lemma cl_line r e fuel h h' k : (e = [] \/ e = [CR]) -> length r < fuel ->
  Forall (matches content_length) (cl_elems [trim r]) -> Forall (fun d => decimal_value d = k) (cl_elems [trim r]) ->
  (N.of_nat k <= OFF_T_MAX)%N -> (h_size h = None \/ h_size h = Some (N.of_nat k)) ->
  cl_loop fuel (r ++ e ++ [LF]) h = Some h' -> h_size h' = Some (N.of_nat k).
Proof.
  intros He Hf Hm Hv Hmax Hs H. unfold cl_elems, cl_pieces in Hm, Hv. simpl flat_map in Hm, Hv. rewrite app_nil_r in Hm, Hv.
  destruct (trim_decomp r) as (w1 & w2 & Er & H1 & H2).
  destruct fuel as [|f]; [lia|].
  assert (E1 : cl_loop (S f) (r ++ e ++ [LF]) h = cl_loop (S f) (trim r ++ w2 ++ e ++ [LF]) h).
  { rewrite Er at 1. rewrite <- !app_assoc. cbn [cl_loop]. unfold str_numblanks. rewrite (drop_blanks_app w1 _ H1). reflexivity. }
  assert (Ht : cl_tail (w2 ++ e ++ [LF])).
  { destruct He as [-> | ->]; [exists w2, LF, []|exists w2, CR, [LF]]; repeat split; auto. }
  assert (Hlen : length (trim r) < S f) by (rewrite Er, !length_app in Hf; lia).
  rewrite E1 in H. rewrite (cl_value _ (trim r) (le_n _) (S f) h h' _ k Ht Hm Hv Hmax Hs Hlen H). reflexivity.
Qed.

Lemma step_main ver code h l n v h1 : crel l (n, v) -> bodyless code = false ->
  interp_line ver code false h (l ++ [LF]) = Some h1 ->
  h_chunk h1 = h_chunk h || (bytes_eqb (lower n) s_transfer_encoding && has_chunked [v]) /\
  (bytes_eqb (lower n) s_transfer_encoding = true -> h_ignore_cl h1 = h_ignore_cl h || negb (h_chunk h1)) /\
  (bytes_eqb (lower n) s_transfer_encoding = false -> h_ignore_cl h1 = h_ignore_cl h) /\
  (bytes_eqb (lower n) s_transfer_encoding = false -> bytes_eqb (lower n) s_content_length = false -> h_size h1 = h_size h) /\
  (bytes_eqb (lower n) s_content_length = true -> h_ignore_cl h = false -> forall k,
     Forall (matches content_length) (cl_elems [v]) -> Forall (fun d => decimal_value d = k) (cl_elems [v]) ->
     (N.of_nat k <= OFF_T_MAX)%N -> (h_size h = None \/ h_size h = Some (N.of_nat k)) -> h_size h1 = Some (N.of_nat k)).
Proof.
  intros Hc Hb H. destruct (crel_line _ _ _ Hc) as (r & e & Eh & He & -> & Hn). rewrite Eh in H.
  assert (Hlen : length r < length (n ++ COLON :: r ++ e ++ [LF])) by (rewrite length_app; cbn [length]; rewrite length_app; lia).
  destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:Ete.
  - pose proof (line_te _ _ _ _ _ _ _ Hn Ete H) as H'. rewrite Hb in H'.
    replace (code =? 304) with false in H' by (unfold bodyless in Hb; destruct (code =? 304); [rewrite !orb_true_r in Hb; discriminate|reflexivity]).
    cbn [negb andb] in H'. destruct H' as (h'' & Etl & ->).
    pose proof (te_line r e _ h h'' He Hlen Etl) as Eh''. subst h''.
    assert (Hcl : bytes_eqb (lower n) s_content_length = false).
    { apply bytes_eqb_eq in Ete. rewrite Ete. destruct w_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X). exact X. }
    unfold has_chunked, tnames.
    destruct (existsb (bytes_eqb s_chunked) (map coding_name (list_elems [trim r])));
      destruct h as [s c i cl]; destruct c, i; cbn;
      repeat split; intros; try discriminate; try reflexivity; rewrite Hcl in *; discriminate.
  - cbn [andb]. rewrite orb_false_r.
    destruct (bytes_eqb (lower n) s_content_length) eqn:Ecl.
    + pose proof (line_cl _ _ _ _ _ _ _ Hn Ecl H) as H'. rewrite Hb in H'. cbn [negb andb] in H'.
      destruct (h_ignore_cl h) eqn:Ei; cbn [negb] in H'.
      * subst. repeat split; intros; first [reflexivity | congruence].
      * destruct (cl_loop_pres _ _ _ _ H') as [Ec Ei'].
        split; [exact Ec|]. split; [discriminate|]. split; [intros _; rewrite Ei'; exact Ei|]. split; [discriminate|].
        intros _ _ k Hm Hv Hmax Hs. exact (cl_line r e _ h h1 k He Hlen Hm Hv Hmax Hs H').
    + destruct (line_other _ _ _ _ _ _ _ Hn Ecl Ete H) as (E1 & E2 & E3).
      repeat split; auto; discriminate.
Qed.

Lemma has_chunked_nil : has_chunked [] = false. Proof. reflexivity. Qed.

Lemma interp_main ver code ls fs : Forall2 crel ls fs -> bodyless code = false ->
  forall h h', interp ver code false h ls = Some h' ->
  h_chunk h' = h_chunk h || has_chunked (field_values s_transfer_encoding fs) /\
  (h_ignore_cl h = true -> h_ignore_cl h' = true) /\
  (field_values s_transfer_encoding fs <> [] -> h_chunk h' = false -> h_ignore_cl h' = true) /\
  (field_values s_transfer_encoding fs = [] -> h_ignore_cl h' = h_ignore_cl h) /\
  (field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [] -> h_size h' = h_size h) /\
  (field_values s_transfer_encoding fs = [] -> h_ignore_cl h = false -> forall k,
     Forall (matches content_length) (cl_elems (field_values s_content_length fs)) ->
     Forall (fun d => decimal_value d = k) (cl_elems (field_values s_content_length fs)) ->
     (N.of_nat k <= OFF_T_MAX)%N -> (h_size h = None \/ h_size h = Some (N.of_nat k)) ->
     field_values s_content_length fs <> [] -> h_size h' = Some (N.of_nat k)).
Proof.
  induction 1 as [|l [n v] ls fs Hc _ IH]; intros Hb h h' H.
  - cbn [interp] in H. injection H as <-. cbn [field_values filter map]. rewrite has_chunked_nil, orb_false_r.
    repeat split; auto; congruence.
  - cbn [interp] in H. destruct (interp_line ver code false h (l ++ [LF])) as [h1|] eqn:E1; [|discriminate].
    destruct (step_main _ _ _ _ _ _ _ Hc Hb E1) as (S1 & S2 & S3 & S4 & S5).
    destruct (IH Hb _ _ H) as (I1 & I2 & I3 & I4 & I5 & I6).
    rewrite !field_values_cons'.
    destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:Ete.
    + assert (Ecl : bytes_eqb (lower n) s_content_length = false).
      { apply bytes_eqb_eq in Ete. rewrite Ete. destruct w_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X). exact X. }
      rewrite Ecl. cbn [andb] in S1. specialize (S2 eq_refl).
      split; [rewrite I1, S1, (has_chunked_cons v (field_values s_transfer_encoding fs)), orb_assoc; reflexivity|].
      split; [intros Hi; apply I2; rewrite S2, Hi; reflexivity|].
      split; [|split; [discriminate|split; [discriminate|discriminate]]].
      intros _ Hch. apply I2. rewrite S2. rewrite I1 in Hch. apply orb_false_iff in Hch as [Hch _]. rewrite Hch. apply orb_true_r.
    + cbn [andb] in S1. rewrite orb_false_r in S1. specialize (S3 eq_refl).
      split; [rewrite I1, S1; reflexivity|].
      split; [intros Hi; apply I2; rewrite S3; exact Hi|].
      split; [intros Hne Hch; exact (I3 Hne Hch)|].
      split; [intros Hte; rewrite I4, S3 by exact Hte; reflexivity|].
      destruct (bytes_eqb (lower n) s_content_length) eqn:Ecl.
      * split; [intros _ X; discriminate X|].
        intros Hte Hi k Hm Hv Hmax Hs _. rewrite cl_elems_cons in Hm, Hv. apply Forall_app in Hm as [Hm1 Hm2], Hv as [Hv1 Hv2].
        pose proof (S5 eq_refl Hi k Hm1 Hv1 Hmax Hs) as Hs1.
        destruct (field_values s_content_length fs) as [|v' vs'] eqn:Efc.
        -- rewrite (I5 Hte eq_refl). exact Hs1.
        -- apply (I6 Hte); [rewrite S3; exact Hi|exact Hm2|exact Hv2|exact Hmax|right; exact Hs1|discriminate].
      * specialize (S4 eq_refl eq_refl).
        split; [intros Hte Hcl; rewrite (I5 Hte Hcl), S4; reflexivity|].
        intros Hte Hi k Hm Hv Hmax Hs Hne. apply (I6 Hte); [rewrite S3; exact Hi|exact Hm|exact Hv|exact Hmax|rewrite S4; exact Hs|exact Hne].
Qed.

(** ** The whole response *)

(** The hypothesis that excludes C13: when a Transfer-Encoding element is
    chunked, the last one is. *)
Definition te_chunked_last (tes : list bytes) : Prop :=
  has_chunked tes = true -> last (tnames tes) [] = s_chunked.

Lemma s_head_c : s_HEAD_c = s_HEAD. Proof. vm_compute. reflexivity. Qed.

Lemma in_last (l : list bytes) d : l <> [] -> In (last l d) l.
Proof.
  induction l as [|a l IH]; intros H; [congruence|]. destruct l as [|b l'].
  - left. reflexivity.
  - right. apply IH. discriminate.
Qed.

Lemma has_chunked_last tes : list_elems tes <> [] -> last (tnames tes) [] = s_chunked -> has_chunked tes = true.
Proof.
  intros Hne Hl. unfold has_chunked. apply existsb_exists. exists (last (tnames tes) []). split.
  - apply in_last. unfold tnames. destruct (list_elems tes); [congruence|discriminate].
  - rewrite Hl. apply bytes_eqb_eq. reflexivity.
Qed.

Lemma cstatus_verified hd v c : cstatus hd = Some (v, c) -> verify_header hd 1 = true.
Proof. unfold cstatus. destruct (verify_header hd 1); [reflexivity|discriminate]. Qed.

Lemma bodyless_200 st : 200 <= st -> bodyless st = (st =? 204) || (st =? 304).
Proof.
  intros H. unfold bodyless. replace (st <? 200) with false by (symmetry; apply Nat.ltb_ge; exact H).
  rewrite andb_false_r. reflexivity.
Qed.

Theorem curl_go_final rp eof m f close x codes ver code ls b tr r cl trunc resp r' c' :
  unfold_obs_fold (rp_base rp) PFields = false -> consume_ws_lines (rp_base rp) = false ->
  ws_colon (rp_base rp) = false ->
  bare_cr_chunk (rp_base rp) = false -> bare_lf (rp_base rp) PTrailer = false ->
  bare_cr_trailer (rp_base rp) = false ->
  bytes_eqb m s_CONNECT = false -> (N.of_nat (length x) <= OFF_T_MAX)%N ->
  curl_go (S f) eof (bytes_eqb m s_HEAD_c) close x = CAccept codes ver code ls b tr r cl trunc ->
  Resp rp eof m x resp r' c' -> 200 <= rsp_status resp ->
  te_chunked_last (field_values s_transfer_encoding (rsp_fields resp)) ->
  codes = [] /\ trunc = false /\ rsp_status resp = code /\ rsp_body resp = b /\ r' = r.
Proof.
  intros Hu Hcw Hwc Hbc Hbl Hbt Hcn Hmax Hc HR Hst Hte.
  inversion HR as [x0 maj minor st rs fs xb body tr' x' c0 c1 Hh Hmaj Hb Hcon]; subst.
  cbn [rsp_status rsp_body rsp_fields] in *.
  inversion Hh as [x0 c xa ver0 st0 rs0 fs0 xb0 Epl Hsl HF]; subst.
  cbn [curl_go] in Hc.
  destruct (split_lf x) as [[raw x1c]|] eqn:Es; [|destruct (eof || _); discriminate].
  destruct (ci_prefix s_HTTP_slash (raw ++ [LF])) eqn:Ep; [|discriminate]. cbn [negb] in Hc.
  destruct (cstatus (raw ++ [LF])) as [[ver0 code0]|] eqn:Ecs; [|discriminate].
  destruct (split_lf_spec _ _ _ Es) as [Ex Hlf].
  destruct (verified_shape raw [] 1 Hlf (cstatus_verified _ _ _ Ecs)) as (e & He & Exe & Hall & _ & _).
  rewrite app_nil_r in Exe.
  assert (Ex' : x = strip_cr1 raw ++ e ++ x1c) by (rewrite Ex, app_assoc, <- app_assoc; change (LF :: x1c) with ([LF] ++ x1c); rewrite app_assoc, Exe, <- app_assoc; reflexivity).
  rewrite Ex' in Epl. destruct (HapReq.pline_any _ _ _ _ _ Hall He _ _ Epl) as [-> ->].
  rewrite Exe in Ep, Ecs.
  destruct (CurlRespAgree.curl_sl_agree rp _ e minor st rs ver0 code0
              ltac:(destruct He as [-> | ->]; auto) Ep Ecs Hsl) as [Ecode Ever]. subst code0.
  destruct (fields_xfields _ _ _ _ _ _ _ Hu Hcw ltac:(exact Hwc) HF) as (o & fs' & Eo & -> & HX).
  cbn [flush] in Eo. injection Eo as <-. cbn [app] in *.
  destruct (clines_fields _ _ _ _ HX (S (length x1c)) eof 0 (Nat.lt_succ_diag_r _))
    as [(ls' & El & Hrel & Hlen)|(ls' & El)]; rewrite El in Hc; [|discriminate].
  set (head := bytes_eqb m s_HEAD_c) in Hc.
  destruct (interp ver0 st head (hst0 ver0 st close) ls') as [h|] eqn:Ei; [|discriminate].
  replace (st <? 100) with false in Hc by (symmetry; apply Nat.ltb_ge; lia).
  replace (st =? 101) with false in Hc by (symmetry; apply Nat.eqb_neq; lia).
  replace (st <? 200) with false in Hc by (symmetry; apply Nat.ltb_ge; lia).
  destruct (cbody eof (S (length ls')) (cframing head h) xb) as [b0 tr0 x3| |] eqn:Eb; try discriminate.
  injection Hc as <- _ <- _ <- _ <- _ <-.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  assert (Htun : tunnel m st = false).
  { unfold tunnel. rewrite Hcn. replace (st =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  assert (Hnb : no_body m st = head || bodyless st).
  { unfold no_body, head, bodyless. rewrite s_head_c.
    replace ((100 <=? st) && (st <? 200)) with false by
      (replace (st <? 200) with false by (symmetry; apply Nat.ltb_ge; exact Hst); rewrite andb_false_r; reflexivity).
    cbn [orb]. destruct (bytes_eqb m s_HEAD); reflexivity. }
  assert (Hlxb : length xb <= length x) by (rewrite Ex; rewrite length_app; cbn [length]; lia).
  inversion Hb as [? Ht1 | ? Ht1 Hnb1 | ? Ht1 Hnb1 Htc Heof | ? Ht1 Hnb1 Hte1 Hcl1 Heof
                  | ? body1 tr1 x1'' f1 Ht1 Hnb1 Hor Hbody]; subst.
  - congruence.
  - (* no content *)
    rewrite Hnb in Hnb1. destruct head eqn:Ehd.
    + cbn [cframing cbody] in Eb. injection Eb as <- _ <-. auto.
    + cbn [orb] in Hnb1.
      destruct (interp_bodyless _ _ _ _ _ Hrel Hnb1 _ _ Ei) as (Es1 & Es2 & Es3).
      unfold cframing in Eb. rewrite Es1, Es2, Es3 in Eb. unfold hst0 in Eb. cbn [h_size h_chunk h_ignore_cl orb] in Eb.
      rewrite (bodyless_200 st Hst) in Hnb1. rewrite Hnb1 in Eb. injection Eb as <- _ <-. auto.
  - (* Transfer-Encoding without a final chunked: until the connection closes *)
    rewrite Hnb in Hnb1. apply orb_false_iff in Hnb1 as [Ehd Hbl0]. rewrite Ehd in Ei, Eb.
    destruct (interp_main _ _ _ _ Hrel Hbl0 _ _ Ei) as (I1 & _ & I3 & _).
    destruct Htc as (Hne & Hne' & _ & Hlast & _).
    assert (Hhc : has_chunked (field_values s_transfer_encoding fs') = false).
    { destruct (has_chunked _) eqn:E; [|reflexivity]. exfalso. apply Hlast. exact (Hte E). }
    rewrite Hhc in I1. cbn [hst0 h_chunk orb] in I1.
    pose proof (I3 Hne I1) as Hi.
    unfold cframing in Eb. rewrite Hi, I1 in Eb. cbn [orb] in Eb. cbn [cbody] in Eb. injection Eb as <- _ <-. auto.
  - (* neither field: until the connection closes *)
    rewrite Hnb in Hnb1. apply orb_false_iff in Hnb1 as [Ehd Hbl0]. rewrite Ehd in Ei, Eb.
    destruct (interp_main _ _ _ _ Hrel Hbl0 _ _ Ei) as (I1 & _ & _ & I4 & I5 & _).
    rewrite Hte1 in I1. rewrite has_chunked_nil in I1. cbn [hst0 h_chunk orb] in I1.
    pose proof (I4 Hte1) as Hi. pose proof (I5 Hte1 Hcl1) as Hsz. cbn [hst0 h_ignore_cl h_size] in Hi, Hsz.
    rewrite (bodyless_200 st Hst) in Hbl0. rewrite Hbl0 in Hsz.
    unfold cframing in Eb. rewrite Hi, I1, Hsz in Eb. cbn [orb cbody] in Eb. injection Eb as <- _ <-. auto.
  - rewrite Hnb in Hnb1. apply orb_false_iff in Hnb1 as [Ehd Hbl0]. rewrite Ehd in Ei, Eb.
    destruct (interp_main _ _ _ _ Hrel Hbl0 _ _ Ei) as (I1 & _ & _ & I4 & _ & I6).
    inversion Hbody as [? ? ? ? Hte2 Hel2 _ Hlast2 _ _ _ _ _ Hch | ? n bL xL Hte2 Hcl2 Hall2 Hdec2 _ Exb Hln | ? Hte2 Hcl2].
    + (* chunked *)
      pose proof (has_chunked_last _ Hel2 Hlast2) as Hhc. rewrite Hhc in I1. cbn [hst0 h_chunk orb] in I1.
      unfold cframing in Eb. rewrite I1 in Eb. rewrite orb_true_r in Eb. cbn [cbody] in Eb.
      destruct (CurlChunkAgree.curl_cchunked_agree _ _ _ _ _ _ _ _ _ _ Hbc Hbl Hbt Hch Eb) as [-> ->]. auto.
    + (* Content-Length *)
      subst.
      rewrite Hte2, has_chunked_nil in I1. cbn [hst0 h_chunk orb] in I1.
      pose proof (I4 Hte2) as Hi. cbn [hst0 h_ignore_cl] in Hi.
      assert (Hn : (N.of_nat (length body) <= OFF_T_MAX)%N).
      { eapply N.le_trans; [|exact Hmax].
        rewrite length_app in Hlxb. lia. }
      assert (Hfv : field_values s_content_length fs' <> []) by (intros E; rewrite E in Hcl2; apply Hcl2; reflexivity).
      pose proof (I6 Hte2 eq_refl (length body) Hall2 Hdec2 Hn ltac:(left; cbn [hst0 h_size]; rewrite (bodyless_200 st Hst) in Hbl0; rewrite Hbl0; reflexivity) Hfv) as Hsz.
      unfold cframing in Eb. rewrite Hi, I1, Hsz in Eb. cbn [orb] in Eb.
      destruct (length body) as [|k] eqn:Ek.
      * cbn in Eb. injection Eb as <- _ <-. destruct body; [|discriminate]. auto.
      * replace (N.of_nat (S k)) with (N.pos (Pos.of_succ_nat k)) in Eb by reflexivity. cbn [cbody] in Eb.
        replace (N.pos (Pos.of_succ_nat k)) with (N.of_nat (length body)) in Eb by (rewrite Ek; reflexivity).
        rewrite length_app, Nat2N.inj_add in Eb.
        replace ((N.of_nat (length body) + N.of_nat (length r') <? N.of_nat (length body))%N) with false in Eb
          by (symmetry; apply N.ltb_ge; lia).
        rewrite Nat2N.id, HapChunked.firstn_app_len, HapChunked.skipn_app_len in Eb. injection Eb as <- _ <-. auto.
    + exfalso. destruct Hor; contradiction.
Qed.

Corollary curl_resp_agree rp eof m x codes ver code ls b tr r cl trunc resp r' c' :
  unfold_obs_fold (rp_base rp) PFields = false -> consume_ws_lines (rp_base rp) = false ->
  ws_colon (rp_base rp) = false ->
  bare_cr_chunk (rp_base rp) = false -> bare_lf (rp_base rp) PTrailer = false ->
  bare_cr_trailer (rp_base rp) = false ->
  bytes_eqb m s_CONNECT = false -> (N.of_nat (length x) <= OFF_T_MAX)%N ->
  curl_resp eof m x = CAccept codes ver code ls b tr r cl trunc ->
  Resp rp eof m x resp r' c' -> 200 <= rsp_status resp ->
  te_chunked_last (field_values s_transfer_encoding (rsp_fields resp)) ->
  codes = [] /\ trunc = false /\ rsp_status resp = code /\ rsp_body resp = b /\ r' = r.
Proof. unfold curl_resp. apply curl_go_final. Qed.

(** ** Interim responses *)

Theorem curl_go_interim rp eof m f close x codes ver code ls b tr r cl trunc resp x1 c1 :
  unfold_obs_fold (rp_base rp) PFields = false -> consume_ws_lines (rp_base rp) = false ->
  ws_colon (rp_base rp) = false ->
  curl_go (S f) eof (bytes_eqb m s_HEAD_c) close x = CAccept codes ver code ls b tr r cl trunc ->
  Resp rp eof m x resp x1 c1 -> interim (rsp_status resp) = true ->
  length x1 <= length x /\
  exists close' codes', codes = rsp_status resp :: codes' /\
    curl_go f eof (bytes_eqb m s_HEAD_c) close' x1 = CAccept codes' ver code ls b tr r cl trunc.
Proof.
  intros Hu Hcw Hwc Hc HR Hst.
  inversion HR as [x0 maj minor st rs fs xb body tr' x' c0 c2 Hh Hmaj Hb Hcon]; subst.
  cbn [rsp_status rsp_body rsp_fields] in *.
  inversion Hh as [x0 c xa ver0 st0 rs0 fs0 xb0 Epl Hsl HF]; subst.
  cbn [curl_go] in Hc.
  destruct (split_lf x) as [[raw x1c]|] eqn:Es; [|destruct (eof || _); discriminate].
  destruct (ci_prefix s_HTTP_slash (raw ++ [LF])) eqn:Ep; [|discriminate]. cbn [negb] in Hc.
  destruct (cstatus (raw ++ [LF])) as [[ver0 code0]|] eqn:Ecs; [|discriminate].
  destruct (split_lf_spec _ _ _ Es) as [Ex Hlf].
  destruct (verified_shape raw [] 1 Hlf (cstatus_verified _ _ _ Ecs)) as (e & He & Exe & Hall & _ & _).
  rewrite app_nil_r in Exe.
  assert (Ex' : x = strip_cr1 raw ++ e ++ x1c) by (rewrite Ex, app_assoc, <- app_assoc; change (LF :: x1c) with ([LF] ++ x1c); rewrite app_assoc, Exe, <- app_assoc; reflexivity).
  rewrite Ex' in Epl. destruct (HapReq.pline_any _ _ _ _ _ Hall He _ _ Epl) as [-> ->].
  rewrite Exe in Ep, Ecs.
  destruct (CurlRespAgree.curl_sl_agree rp _ e minor st rs ver0 code0
              ltac:(destruct He as [-> | ->]; auto) Ep Ecs Hsl) as [Ecode Ever]. subst code0.
  destruct (fields_xfields _ _ _ _ _ _ _ Hu Hcw ltac:(exact Hwc) HF) as (o & fs' & Eo & -> & HX).
  cbn [flush] in Eo. injection Eo as <-. cbn [app] in *.
  destruct (clines_fields _ _ _ _ HX (S (length x1c)) eof 0 (Nat.lt_succ_diag_r _))
    as [(ls' & El & Hrel & Hlen)|(ls' & El)]; rewrite El in Hc; [|discriminate].
  destruct (interp ver0 st (bytes_eqb m s_HEAD_c) (hst0 ver0 st close) ls') as [h|] eqn:Ei; [|discriminate].
  unfold interim in Hst. apply andb_true_iff in Hst as [Hst H101]. apply andb_true_iff in Hst as [H100 H200].
  apply negb_true_iff in H101. apply Nat.leb_le in H100. apply Nat.ltb_lt in H200.
  replace (st <? 100) with false in Hc by (symmetry; apply Nat.ltb_ge; lia).
  rewrite H101 in Hc. replace (st <? 200) with true in Hc by (symmetry; apply Nat.ltb_lt; lia).
  assert (Htun : tunnel m st = false).
  { unfold tunnel. rewrite H101. replace (st <=? 299) with true by (symmetry; apply Nat.leb_le; lia).
    replace (200 <=? st) with false by (symmetry; apply Nat.leb_gt; lia). rewrite andb_false_r. reflexivity. }
  assert (Hnb : no_body m st = true).
  { unfold no_body. replace (100 <=? st) with true by (symmetry; apply Nat.leb_le; lia).
    replace (st <? 200) with true by (symmetry; apply Nat.ltb_lt; lia). rewrite orb_true_r. reflexivity. }
  assert (Hx1 : x1 = xb).
  { inversion Hb; subst; congruence. }
  subst x1. split; [rewrite Ex; rewrite length_app; cbn [length]; lia|].
  destruct (curl_go f eof (bytes_eqb m s_HEAD_c) (h_close h) xb) as [ks v0 c0' l0 b0 t0 x3 cl0 tr0| |] eqn:Eg;
    cbn [cons_code] in Hc; try discriminate.
  injection Hc as <- <- <- <- <- <- <- <- <-. exists (h_close h), ks. split; [reflexivity|exact Eg].
Qed.

Lemma exchange_nonnil rp eof up m x rs x' c : Exchange rp eof up m x rs x' c -> rs <> [].
Proof. destruct 1; discriminate. Qed.

Definition r0 : response := mkResponse (0, 0) 0 [] [] [] [].

(** The whole exchange: curl's list of interim codes is the RFC's, and the
    final response agrees as in [curl_resp_agree].  A 101 is excluded
    (C9: curl reads an unrequested 101 as the final response). *)
Theorem curl_exchange_agree rp eof up m x rs x' c codes ver code ls b tr r cl trunc :
  unfold_obs_fold (rp_base rp) PFields = false -> consume_ws_lines (rp_base rp) = false ->
  ws_colon (rp_base rp) = false ->
  bare_cr_chunk (rp_base rp) = false -> bare_lf (rp_base rp) PTrailer = false ->
  bare_cr_trailer (rp_base rp) = false ->
  bytes_eqb m s_CONNECT = false -> (N.of_nat (length x) <= OFF_T_MAX)%N ->
  curl_resp eof m x = CAccept codes ver code ls b tr r cl trunc ->
  Exchange rp eof up m x rs x' c ->
  Forall (fun q => rsp_status q <> 101) rs -> 200 <= rsp_status (last rs r0) ->
  te_chunked_last (field_values s_transfer_encoding (rsp_fields (last rs r0))) ->
  codes = map rsp_status (removelast rs) /\ trunc = false /\
  rsp_status (last rs r0) = code /\ rsp_body (last rs r0) = b /\ x' = r.
Proof.
  intros Hu Hcw Hwc Hbc Hbl Hbt Hcn Hmax Hc HX.
  unfold curl_resp in Hc. remember (length x) as f eqn:Ef in Hc. clear Ef.
  remember false as close eqn:Ecl in Hc. clear Ecl. revert f close codes Hc Hmax.
  induction HX as [x q x' c HR Hi | x q x1 c1 rs x' c HR Hi HX IH]; intros f close codes Hc Hmax Hf Hst Hte.
  - cbn [last removelast map] in *. exact (curl_go_final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hu Hcw Hwc Hbc Hbl Hbt Hcn Hmax Hc HR Hst Hte).
  - inversion Hf as [|? ? Hq Hf']; subst.
    assert (Him : interim (rsp_status q) = true).
    { unfold interim_up in Hi. replace (rsp_status q =? 101) with false in Hi by (symmetry; apply Nat.eqb_neq; exact Hq).
      rewrite andb_false_r, orb_false_r in Hi. exact Hi. }
    destruct (curl_go_interim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hu Hcw Hwc Hc HR Him) as (Hl & close' & codes' & -> & Eg).
    destruct f as [|f']; [discriminate|].
    pose proof (exchange_nonnil _ _ _ _ _ _ _ _ HX) as Hne.
    replace (last (q :: rs) r0) with (last rs r0) in * by (destruct rs; [congruence|reflexivity]).
    replace (removelast (q :: rs)) with (q :: removelast rs) by (destruct rs; [congruence|reflexivity]).
    destruct (IH f' close' codes' Eg ltac:(eapply N.le_trans; [|exact Hmax]; lia) Hf' Hst Hte) as (-> & H2).
    split; [reflexivity|exact H2].
Qed.

From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.

(** The witness of C13 ([CurlRespDev.curl_dev_te_chunked_identity])
    violates [te_chunked_last]: there curl and every profile disagree. *)
Example te_chunked_last_c13 : ~ te_chunked_last [s2b "chunked"; s2b "identity"].
Proof. unfold te_chunked_last. intros H. specialize (H eq_refl). vm_compute in H. discriminate H. Qed.

(** The common spellings satisfy it. *)
Example te_chunked_last_examples :
  te_chunked_last [s2b "chunked"] /\ te_chunked_last [s2b "identity, chunked"] /\
  te_chunked_last [s2b "identity"; s2b "chunked"] /\ te_chunked_last [s2b "identity"].
Proof. unfold te_chunked_last. repeat split; vm_compute; intros; first [reflexivity | discriminate]. Qed.
