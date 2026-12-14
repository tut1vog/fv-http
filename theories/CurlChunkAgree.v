(** * curl's chunked decoder reads RFC chunked bodies as the RFC does

    [curl_chunked_agree]: when an RFC recipient reads a chunked body
    ([Spec.Chunked]) and curl's decoder ([CurlCore.chunk_run], a model of
    [httpchunk_readwrite]) finishes on the same bytes, curl decodes the
    same data and stops at the same byte.  The deviations of the decoder
    ([CurlRespDev], C1 and C2) all accept bytes that no RFC recipient
    accepts, so they never move the end of a body that both accept.

    The proof goes through [Deviation.XChunked] with nginx's deviations
    ([NgxChunked.rfc_to_nginx]): chunk lines up to CRLF, extensions
    skipped, trailer lines skipped up to CRLF.  It assumes the three
    profile choices that theorem assumes (a bare CR is not accepted in a
    chunk line or a trailer line, and trailer lines end in CRLF). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Deviation CurlCore CurlResp.
From FvHttp Require NgxChunked HapChunked.
Import ListNotations.

(** ** Runs of the decoder *)

Section Run.
Variable hl : nat.

(** [run_to st u st' os]: from [st], the decoder consumes all of [u],
    writes [os], and is then in [st'], whatever follows. *)
Definition run_to (st : chst) (u : bytes) (st' : chst) (os : list chout) : Prop :=
  forall v s2 o2 r2, chunk_run hl st' v = (s2, o2, r2) -> chunk_run hl st (u ++ v) = (s2, os ++ o2, r2).

(** [fails st u]: the decoder fails within [u], whatever follows. *)
Definition fails (st : chst) (u : bytes) : Prop :=
  forall v, fst (fst (chunk_run hl st (u ++ v))) = ChFailed.

(** Either outcome, with the data written. *)
Definition ends (st : chst) (u : bytes) (d : bytes) : Prop :=
  (exists os, run_to st u ChDone os /\ chunk_data os = d) \/ fails st u.

Lemma run_failed v : fst (fst (chunk_run hl ChFailed v)) = ChFailed.
Proof. destruct v; reflexivity. Qed.

Lemma run_done v : chunk_run hl ChDone v = (ChDone, [], v).
Proof. destruct v; reflexivity. Qed.

Lemma run_to_nil st : run_to st [] st [].
Proof. intros v s2 o2 r2 H. exact H. Qed.

Lemma run_to_trans st u s1 o1 w s2 o2 :
  run_to st u s1 o1 -> run_to s1 w s2 o2 -> run_to st (u ++ w) s2 (o1 ++ o2).
Proof.
  intros H1 H2 v a b c H. rewrite <- app_assoc. rewrite (H1 _ _ _ _ (H2 _ _ _ _ H)).
  rewrite app_assoc. reflexivity.
Qed.

Lemma fails_app st u w : fails st u -> fails st (u ++ w).
Proof. intros H v. rewrite <- app_assoc. apply H. Qed.

Lemma fails_trans st u s1 o1 w : run_to st u s1 o1 -> fails s1 w -> fails st (u ++ w).
Proof.
  intros H1 H2 v. rewrite <- app_assoc. specialize (H2 v).
  destruct (chunk_run hl s1 (w ++ v)) as [[a b] c] eqn:E. rewrite (H1 _ _ _ _ E). exact H2.
Qed.

Lemma chunk_data_app a b : chunk_data (a ++ b) = chunk_data a ++ chunk_data b.
Proof. induction a as [|o a IH]; [reflexivity|]. destruct o; simpl; rewrite IH; reflexivity. Qed.

Lemma ends_trans st u s1 o1 w d1 d2 :
  run_to st u s1 o1 -> chunk_data o1 = d1 -> ends s1 w d2 -> ends st (u ++ w) (d1 ++ d2).
Proof.
  intros H1 Hd [(os & H2 & Hd2)|H2].
  - left. exists (o1 ++ os). split; [exact (run_to_trans _ _ _ _ _ _ _ H1 H2)|].
    rewrite chunk_data_app, Hd, Hd2. reflexivity.
  - right. exact (fails_trans _ _ _ _ _ H1 H2).
Qed.

Lemma run_to_trans0 st u s1 w s2 o2 :
  run_to st u s1 [] -> run_to s1 w s2 o2 -> run_to st (u ++ w) s2 o2.
Proof. intros H1 H2. exact (run_to_trans _ _ _ _ _ _ _ H1 H2). Qed.

Lemma ends_trans0 st u s1 o1 w d :
  run_to st u s1 o1 -> chunk_data o1 = [] -> ends s1 w d -> ends st (u ++ w) d.
Proof. intros H1 Hd H2. exact (ends_trans _ _ _ _ _ _ _ H1 Hd H2). Qed.

Lemma run_to_byte st c st1 o1 : stopped st = false -> chunk_byte hl st c = (st1, o1) -> run_to st [c] st1 o1.
Proof. intros Hs Hb v s2 o2 r2 H. cbn [app chunk_run]. rewrite Hs, Hb, H. reflexivity. Qed.

Lemma fails_byte st c : stopped st = false -> fst (chunk_byte hl st c) = ChFailed -> fails st [c].
Proof.
  intros Hs Hb v. cbn [app chunk_run]. rewrite Hs.
  destruct (chunk_byte hl st c) as [st1 o1]. simpl in Hb. subst st1.
  pose proof (run_failed v) as F. destruct (chunk_run hl ChFailed v) as [[a b] r]. exact F.
Qed.

(** ** One byte *)

Lemma byte_hex hex c : isxdigit c = true -> length hex < CHUNK_MAXNUM_LEN ->
  chunk_byte hl (ChHex hex) c = (ChHex (hex ++ [c]), []).
Proof.
  intros Hx Hl. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter]. rewrite Hx.
  replace (CHUNK_MAXNUM_LEN <=? length hex) with false by (symmetry; apply Nat.leb_gt; exact Hl). reflexivity.
Qed.

Lemma byte_hex_full hex c : isxdigit c = true -> CHUNK_MAXNUM_LEN <= length hex ->
  fst (chunk_byte hl (ChHex hex) c) = ChFailed.
Proof.
  intros Hx Hl. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter]. rewrite Hx.
  replace (CHUNK_MAXNUM_LEN <=? length hex) with true by (symmetry; apply Nat.leb_le; exact Hl). reflexivity.
Qed.

Lemma byte_hex_end h hex c n rest : isxdigit c = false -> c <> LF ->
  str_num_base 16 OFF_T_MAX (h :: hex) = NumOk n rest ->
  chunk_byte hl (ChHex (h :: hex)) c = (ChLf n, []).
Proof.
  intros Hx Hc Hn. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter]. rewrite Hx, Hn.
  cbn [chunk_byte_go stopped chunk_iter]. rewrite (NgxChunked.byte_eqb_false _ _ Hc). reflexivity.
Qed.

Lemma byte_hex_ovf h hex c : isxdigit c = false ->
  (forall n rest, str_num_base 16 OFF_T_MAX (h :: hex) <> NumOk n rest) ->
  fst (chunk_byte hl (ChHex (h :: hex)) c) = ChFailed.
Proof.
  intros Hx Hn. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter]. rewrite Hx.
  destruct (str_num_base 16 OFF_T_MAX (h :: hex)) as [n rest| |]; [exfalso; exact (Hn n rest eq_refl)|reflexivity|reflexivity].
Qed.

Lemma byte_lf_skip n c : c <> LF -> chunk_byte hl (ChLf n) c = (ChLf n, []).
Proof. intros Hc. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter]. rewrite (NgxChunked.byte_eqb_false _ _ Hc). reflexivity. Qed.

Lemma byte_lf_end n : chunk_byte hl (ChLf n) LF = ((if (n =? 0)%N then ChTrailer [] else ChData n), []).
Proof. unfold chunk_byte. cbn. destruct (n =? 0)%N; reflexivity. Qed.

Lemma byte_data k c : chunk_byte hl (ChData k) c = ((if (k =? 1)%N then ChPostLf else ChData (k - 1)), [OData c]).
Proof. unfold chunk_byte. cbn. destruct (k =? 1)%N; reflexivity. Qed.

Lemma byte_post_cr : chunk_byte hl ChPostLf CR = (ChPostLf, []).
Proof. reflexivity. Qed.

Lemma byte_post_lf : chunk_byte hl ChPostLf LF = (ChHex [], []).
Proof. reflexivity. Qed.

Lemma byte_tr tr c : isnewline c = false -> length tr + 2 <= DYN_H1_TRAILER ->
  chunk_byte hl (ChTrailer tr) c = (ChTrailer (tr ++ [c]), []).
Proof.
  intros Hc Hl. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter]. rewrite Hc.
  replace (DYN_H1_TRAILER <? length tr + 2) with false by (symmetry; apply Nat.ltb_ge; exact Hl). reflexivity.
Qed.

Lemma byte_tr_long tr c : isnewline c = false -> DYN_H1_TRAILER < length tr + 2 ->
  fst (chunk_byte hl (ChTrailer tr) c) = ChFailed.
Proof.
  intros Hc Hl. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter]. rewrite Hc.
  replace (DYN_H1_TRAILER <? length tr + 2) with true by (symmetry; apply Nat.ltb_lt; exact Hl). reflexivity.
Qed.

Lemma byte_post_first c : isnewline c = false ->
  chunk_byte hl ChTrailerPostCr c = (ChTrailer [c], []).
Proof. intros Hc. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter]. rewrite Hc. cbn [negb chunk_byte_go stopped chunk_iter]. rewrite Hc. reflexivity. Qed.

Lemma byte_tr_cr b tr : length (b :: tr) + 3 <= DYN_H1_TRAILER ->
  verify_header ((b :: tr) ++ [CR; LF]) hl = true ->
  chunk_byte hl (ChTrailer (b :: tr)) CR = (ChTrailerCr, [OTrailer ((b :: tr) ++ [CR; LF])]).
Proof.
  intros Hl Hv. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter isnewline].
  replace (DYN_H1_TRAILER <? length (b :: tr) + 3) with false by (symmetry; apply Nat.ltb_ge; exact Hl).
  rewrite Hv. reflexivity.
Qed.

Lemma byte_tr_cr_bad b tr :
  ~ (length (b :: tr) + 3 <= DYN_H1_TRAILER /\ verify_header ((b :: tr) ++ [CR; LF]) hl = true) ->
  fst (chunk_byte hl (ChTrailer (b :: tr)) CR) = ChFailed.
Proof.
  intros H. unfold chunk_byte. cbn [chunk_byte_go stopped chunk_iter isnewline].
  destruct (DYN_H1_TRAILER <? length (b :: tr) + 3) eqn:E; [reflexivity|].
  destruct (verify_header ((b :: tr) ++ [CR; LF]) hl) eqn:Ev; [|reflexivity].
  exfalso. apply H. split; [apply Nat.ltb_ge; exact E|reflexivity].
Qed.

Lemma byte_trcr_lf : chunk_byte hl ChTrailerCr LF = (ChTrailerPostCr, []).
Proof. reflexivity. Qed.

Lemma byte_tr0_cr : chunk_byte hl (ChTrailer []) CR = (ChStop, []).
Proof. reflexivity. Qed.

Lemma byte_post_cr' : chunk_byte hl ChTrailerPostCr CR = (ChStop, []).
Proof. reflexivity. Qed.

Lemma byte_stop_lf : chunk_byte hl ChStop LF = (ChDone, []).
Proof. reflexivity. Qed.

(** ** Segments *)

Lemma one_app (c : byte) (u : bytes) : c :: u = [c] ++ u.
Proof. reflexivity. Qed.

Lemma seg_hex u : forall h, Forall (fun c => isxdigit c = true) u ->
  run_to (ChHex h) u (ChHex (h ++ u)) [] \/ fails (ChHex h) u.
Proof.
  induction u as [|c u IH]; intros h Hu.
  - left. rewrite app_nil_r. apply run_to_nil.
  - inversion Hu as [|? ? Hc Hu']; subst. rewrite one_app.
    destruct (Nat.lt_ge_cases (length h) CHUNK_MAXNUM_LEN) as [Hl|Hl].
    + assert (B : run_to (ChHex h) [c] (ChHex (h ++ [c])) []) by
        (apply run_to_byte; [reflexivity|apply byte_hex; assumption]).
      destruct (IH (h ++ [c]) Hu') as [H|H].
      * left. rewrite <- app_assoc in H.
        exact (run_to_trans0 _ _ _ _ _ _ B H).
      * right. exact (fails_trans _ _ _ _ _ B H).
    + right. apply fails_app. apply fails_byte; [reflexivity|apply byte_hex_full; assumption].
Qed.

Lemma seg_skip n u : ~ In LF u -> run_to (ChLf n) u (ChLf n) [].
Proof.
  induction u as [|c u IH]; intros Hu; [apply run_to_nil|].
  rewrite one_app.
  apply run_to_trans0 with (s1 := ChLf n).
  - apply run_to_byte; [reflexivity|]. apply byte_lf_skip. intros ->. apply Hu. left. reflexivity.
  - apply IH. intros H. apply Hu. right. exact H.
Qed.

Lemma seg_data d : forall k, d <> [] -> N.of_nat (length d) = k -> run_to (ChData k) d ChPostLf (map OData d).
Proof.
  induction d as [|c d IH]; intros k Hne Hk; [congruence|].
  rewrite one_app. rewrite map_app. destruct d as [|c' d'].
  - cbn in Hk. subst k. cbn [map]. rewrite app_nil_r.
    apply run_to_byte; [reflexivity|]. rewrite byte_data. reflexivity.
  - apply run_to_trans with (s1 := ChData (k - 1)).
    + apply run_to_byte; [reflexivity|]. rewrite byte_data.
      replace (k =? 1)%N with false; [reflexivity|]. symmetry. apply N.eqb_neq. cbn [length] in Hk. lia.
    + apply IH; [discriminate|]. cbn [length] in Hk |- *. lia.
Qed.

(** A trailer line: from the start of a line, the decoder reads [u] CR LF
    ([u] not empty, without CR or LF) and is at the start of the next
    line, or fails. *)
Definition tstart (st : chst) : Prop := st = ChTrailer [] \/ st = ChTrailerPostCr.

Lemma nl_false c : c <> CR -> c <> LF -> isnewline c = false.
Proof. intros H1 H2. unfold isnewline. rewrite (NgxChunked.byte_eqb_false _ _ H1), (NgxChunked.byte_eqb_false _ _ H2). reflexivity. Qed.

Lemma seg_tr u : forall tr, tr <> [] -> Forall (fun c => c <> CR /\ c <> LF) u ->
  run_to (ChTrailer tr) u (ChTrailer (tr ++ u)) [] \/ fails (ChTrailer tr) u.
Proof.
  induction u as [|c u IH]; intros tr Htr Hu.
  - left. rewrite app_nil_r. apply run_to_nil.
  - inversion Hu as [|? ? [Hc1 Hc2] Hu']; subst. rewrite one_app.
    destruct (Nat.le_gt_cases (length tr + 2) DYN_H1_TRAILER) as [Hl|Hl].
    + assert (B : run_to (ChTrailer tr) [c] (ChTrailer (tr ++ [c])) []) by
        (apply run_to_byte; [reflexivity|apply byte_tr; [apply nl_false; assumption|exact Hl]]).
      destruct (IH (tr ++ [c])) as [H|H]; [destruct tr; discriminate|exact Hu'| |].
      * left. rewrite <- app_assoc in H.
        exact (run_to_trans0 _ _ _ _ _ _ B H).
      * right. exact (fails_trans _ _ _ _ _ B H).
    + right. apply fails_app. apply fails_byte; [reflexivity|apply byte_tr_long; [apply nl_false; assumption|exact Hl]].
Qed.

Lemma tr_line st b c : tstart st -> Forall (fun z => z <> CR /\ z <> LF) (b :: c) ->
  (exists l, run_to st ((b :: c) ++ [CR; LF]) ChTrailerPostCr [OTrailer l]) \/ fails st ((b :: c) ++ [CR; LF]).
Proof.
  intros Hst Hu. inversion Hu as [|? ? [Hb1 Hb2] Hc]; subst.
  assert (B : run_to st [b] (ChTrailer [b]) []).
  { apply run_to_byte; [destruct Hst as [-> | ->]; reflexivity|].
    destruct Hst as [-> | ->].
    - apply byte_tr; [apply nl_false; assumption|]. cbv. lia.
    - apply byte_post_first. apply nl_false; assumption. }
  rewrite one_app, <- app_assoc.
  destruct (seg_tr c [b] ltac:(discriminate) Hc) as [H|H].
  2:{ right. rewrite app_assoc. apply fails_app. exact (fails_trans _ _ _ _ _ B H). }
  pose proof (run_to_trans _ _ _ _ _ _ _ B H) as BC. cbn [app] in BC.
  destruct (Nat.le_gt_cases (length (b :: c) + 3) DYN_H1_TRAILER) as [Hl|Hl];
    [destruct (verify_header ((b :: c) ++ [CR; LF]) hl) eqn:Ev|].
  - left. exists ((b :: c) ++ [CR; LF]).
    replace ([b] ++ c ++ [CR; LF]) with (((b :: c) ++ [CR]) ++ [LF]) by (rewrite <- !app_assoc; reflexivity).
    change [OTrailer ((b :: c) ++ [CR; LF])] with ([OTrailer ((b :: c) ++ [CR; LF])] ++ []).
    apply run_to_trans with (s1 := ChTrailerCr).
    + apply run_to_trans0 with (s1 := ChTrailer (b :: c)); [exact BC|].
      apply run_to_byte; [reflexivity|apply byte_tr_cr; assumption].
    + apply run_to_byte; [reflexivity|apply byte_trcr_lf].
  - right. replace ([b] ++ c ++ [CR; LF]) with (((b :: c) ++ [CR]) ++ [LF]) by (rewrite <- !app_assoc; reflexivity).
    apply fails_app. apply (fails_trans _ _ _ _ _ BC). apply fails_byte; [reflexivity|]. apply byte_tr_cr_bad.
    intros [_ E]. congruence.
  - right. replace ([b] ++ c ++ [CR; LF]) with (((b :: c) ++ [CR]) ++ [LF]) by (rewrite <- !app_assoc; reflexivity).
    apply fails_app. apply (fails_trans _ _ _ _ _ BC). apply fails_byte; [reflexivity|]. apply byte_tr_cr_bad.
    intros [E _]. lia.
Qed.

Lemma tr_end st : tstart st -> run_to st [CR; LF] ChDone [].
Proof.
  intros Hst. change [CR; LF] with ([CR] ++ [LF]).
  apply run_to_trans0 with (s1 := ChStop).
  - apply run_to_byte; destruct Hst as [-> | ->]; reflexivity.
  - apply run_to_byte; reflexivity.
Qed.

End Run.

(** ** Bytes *)

Lemma hexdig_x c : is_hexdig c = true -> isxdigit c = true.
Proof. destruct c; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma ext_start_x c : ext_start c = true -> isxdigit c = false /\ c <> LF /\ c <> CR.
Proof. destruct c; vm_compute; intros H; first [discriminate H | split; [reflexivity|split; discriminate]]. Qed.

Lemma span_all (P : byte -> bool) u : Forall (fun c => P c = true) u -> span P u = (u, []).
Proof. induction 1 as [|c u Hc _ IH]; [reflexivity|]. simpl. rewrite Hc, IH. reflexivity. Qed.

Lemma digits_value_hex u : digits_value 16 u = N.of_nat (hex_value u).
Proof. rewrite <- HapChunked.hex_value_N. reflexivity. Qed.

Lemma str_num_hex h u : NgxChunked.all_hex (h :: u) ->
  str_num_base 16 OFF_T_MAX (h :: u) = NumOk (N.of_nat (hex_value (h :: u))) [] \/
  forall n rest, str_num_base 16 OFF_T_MAX (h :: u) <> NumOk n rest.
Proof.
  intros Hu. unfold str_num_base.
  rewrite (span_all (digit_ok 16) (h :: u)).
  2:{ unfold NgxChunked.all_hex in Hu. eapply Forall_impl; [|exact Hu]. intros c Hc. apply hexdig_x. exact Hc. }
  rewrite digits_value_hex.
  destruct (OFF_T_MAX <? N.of_nat (hex_value (h :: u)))%N; [right; discriminate|left; reflexivity].
Qed.

Lemma nl_cr_lf_free u : ~ In LF u -> Forall (fun c => c <> CR) u -> Forall (fun c => c <> CR /\ c <> LF) u.
Proof.
  intros H1 H2. apply Forall_forall. intros c Hc. split.
  - exact (proj1 (Forall_forall _ _) H2 c Hc).
  - intros ->. exact (H1 Hc).
Qed.

(** ** Chunk lines and trailers *)

Lemma trailers_ends lim p hl x x' : Trailers (NgxChunked.nginx_dev lim) p x x' ->
  forall st, tstart st -> exists pre, x = pre ++ x' /\ ends hl st pre [].
Proof.
  induction 1 as [x tr x' Hs _ | x x' _ E | x x1 b c x' _ E Hb _ IH]; intros st Hst.
  - discriminate Hs.
  - apply NgxChunked.next_line_inv in E as [-> _]. exists [CR; LF]. split; [reflexivity|].
    left. exists []. split; [apply tr_end; exact Hst|reflexivity].
  - apply NgxChunked.next_line_inv in E as [-> Hlf].
    destruct (IH ChTrailerPostCr (or_intror eq_refl)) as (pre & -> & He).
    exists ((b :: c) ++ [CR; LF] ++ pre). split; [rewrite <- !app_assoc; reflexivity|].
    destruct (tr_line hl st b c Hst (nl_cr_lf_free _ Hlf Hb)) as [(l & H)|H].
    + rewrite app_assoc. apply (ends_trans0 _ _ _ _ _ _ _ H); [reflexivity|exact He].
    + right. rewrite app_assoc. apply fails_app. exact H.
Qed.

(** The chunk line [hs ++ ext] CR LF: the decoder reads [hs] as the size
    [hex_value hs] and is then ready for the data (or the trailers), or
    fails. *)
Lemma chunk_line_run hl lim hs ext :
  hs <> [] -> NgxChunked.all_hex hs -> chunk_ext_ok (NgxChunked.nginx_dev lim) ext -> ~ In LF (hs ++ ext) ->
  run_to hl (ChHex []) (hs ++ ext ++ [CR; LF])
    (if (hex_value hs =? 0) then ChTrailer [] else ChData (N.of_nat (hex_value hs))) []
  \/ fails hl (ChHex []) (hs ++ ext ++ [CR; LF]).
Proof.
  intros Hne Hh He Hlf.
  assert (Hx : Forall (fun c => isxdigit c = true) hs).
  { eapply Forall_impl; [|exact Hh]. intros c Hc. apply hexdig_x. exact Hc. }
  destruct (seg_hex hl hs [] Hx) as [H1|H1]; [|right; apply fails_app; exact H1].
  cbn [app] in H1.
  (* the first byte after the size, and the rest of the line before LF *)
  assert (Hc : exists c w, ext ++ [CR] = c :: w /\ isxdigit c = false /\ c <> LF /\ ~ In LF w).
  { unfold chunk_ext_ok in He. cbn [ext_skip NgxChunked.nginx_dev] in He.
    destruct He as [-> | (b & r & -> & Hb & Hr)].
    - exists CR, []. split; [reflexivity|split; [reflexivity|split; [discriminate|intros []]]].
    - destruct (ext_start_x b Hb) as (Hb1 & Hb2 & _). exists b, (r ++ [CR]).
      split; [reflexivity|split; [exact Hb1|split; [exact Hb2|]]].
      intros Hin. apply in_app_or in Hin as [Hin|[Hin|[]]]; [|discriminate].
      apply Hlf. apply in_or_app. right. right. exact Hin. }
  destruct Hc as (c & w & Ecw & Hcx & HcLF & Hw).
  replace (hs ++ ext ++ [CR; LF]) with (hs ++ ([c] ++ w) ++ [LF])
    by (change ([c] ++ w) with (c :: w); rewrite <- Ecw, <- !app_assoc; reflexivity).
  destruct hs as [|h hs']; [congruence|].
  destruct (str_num_hex h hs' Hh) as [Hn|Hn].
  - left. apply (run_to_trans0 _ _ _ _ _ _ _ H1).
    rewrite <- app_assoc.
    apply run_to_trans0 with (s1 := ChLf (N.of_nat (hex_value (h :: hs')))).
    + apply run_to_byte; [reflexivity|]. eapply byte_hex_end; [exact Hcx|exact HcLF|exact Hn].
    + apply run_to_trans0 with (s1 := ChLf (N.of_nat (hex_value (h :: hs')))); [apply seg_skip; exact Hw|].
      apply run_to_byte; [reflexivity|]. rewrite byte_lf_end.
      destruct (hex_value (h :: hs')) eqn:Ev; reflexivity.
  - right. apply (fails_trans _ _ _ _ _ _ H1). apply fails_app.
    apply fails_app. apply fails_byte; [reflexivity|]. apply byte_hex_ovf; assumption.
Qed.

Lemma xchunked_ends hl lim p x d x' : bare_cr_chunk p = false ->
  XChunked (NgxChunked.nginx_dev lim) p x d x' -> exists pre, x = pre ++ x' /\ ends hl (ChHex []) pre d.
Proof.
  intros Hbc.
  induction 1 as [x x1 zs ext x' E Hz He HT | x x1 hs ext d x2 data x' E Hh He Hp _ Hl Ex1 _ IH].
  - rewrite Hbc, line_nocr in E. apply NgxChunked.next_line_inv in E as [-> Hlf].
    destruct (HapChunked.hex_of_size zs (HapChunked.zeros_size zs Hz)) as [Hne Hh].
    destruct (trailers_ends lim p hl x1 x' HT (ChTrailer []) (or_introl eq_refl)) as (pre & -> & Ht).
    exists (zs ++ ext ++ [CR; LF] ++ pre). split; [rewrite <- !app_assoc; reflexivity|].
    try rewrite <- app_assoc in Hlf.
    destruct (chunk_line_run hl lim zs ext Hne Hh He Hlf) as [H|H].
    + rewrite HapChunked.zeros_value in H by exact Hz. cbn [Nat.eqb] in H.
      replace (zs ++ ext ++ [CR; LF] ++ pre) with ((zs ++ ext ++ [CR; LF]) ++ pre) by (rewrite <- !app_assoc; reflexivity).
      exact (ends_trans0 _ _ _ _ _ _ _ H eq_refl Ht).
    + right. replace (zs ++ ext ++ [CR; LF] ++ pre) with ((zs ++ ext ++ [CR; LF]) ++ pre) by (rewrite <- !app_assoc; reflexivity).
      apply fails_app. exact H.
  - rewrite Hbc, line_nocr in E. apply NgxChunked.next_line_inv in E as [-> Hlf]. subst x1.
    destruct (HapChunked.hex_of_size hs Hh) as [Hne Hhx].
    destruct IH as (pre & -> & Hi).
    exists (hs ++ ext ++ [CR; LF] ++ d ++ [CR; LF] ++ pre). split; [rewrite <- !app_assoc; reflexivity|].
    try rewrite <- app_assoc in Hlf.
    replace (hs ++ ext ++ [CR; LF] ++ d ++ [CR; LF] ++ pre)
      with ((hs ++ ext ++ [CR; LF]) ++ d ++ ([CR] ++ [LF]) ++ pre) by (rewrite <- !app_assoc; reflexivity).
    destruct (chunk_line_run hl lim hs ext Hne Hhx He Hlf) as [H|H]; [|right; apply fails_app; exact H].
    replace (hex_value hs =? 0) with false in H by (symmetry; apply Nat.eqb_neq; lia).
    assert (Hd : d <> []) by (intros ->; cbn in Hl; lia).
    pose proof (seg_data hl d _ Hd (f_equal N.of_nat Hl)) as HD.
    apply (ends_trans0 _ _ _ _ _ _ _ H eq_refl).
    apply (ends_trans _ _ _ _ _ _ _ _ HD).
    { clear. induction d as [|c d IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
    rewrite <- app_assoc.
    apply (ends_trans0 _ _ _ _ _ _ _ (run_to_byte hl ChPostLf CR _ _ eq_refl (byte_post_cr hl)) eq_refl).
    apply (ends_trans0 _ _ _ _ _ _ _ (run_to_byte hl ChPostLf LF _ _ eq_refl (byte_post_lf hl)) eq_refl).
    exact Hi.
Qed.

(** ** The theorem *)

Theorem curl_chunked_agree p hl x d tr x' os r :
  bare_cr_chunk p = false -> bare_lf p PTrailer = false -> bare_cr_trailer p = false ->
  Chunked p x d tr x' ->
  chunk_run hl (ChHex []) x = (ChDone, os, r) ->
  chunk_data os = d /\ r = x'.
Proof.
  intros Hbc Hbl Hbt HC H.
  destruct (NgxChunked.rfc_to_nginx p x d tr x' HC Hbl Hbt) as [L HX].
  destruct (xchunked_ends hl L p x d x' Hbc (HX L (le_n L))) as (pre & -> & [(os' & Hr & Hd)|Hf]).
  - rewrite (Hr x' ChDone [] x' (run_done hl x')) in H. injection H as <- <-.
    rewrite app_nil_r. auto.
  - specialize (Hf x'). rewrite H in Hf. discriminate Hf.
Qed.

(** And so for curl's body reader: [cchunked] on an RFC chunked body. *)
Corollary curl_cchunked_agree p eof hl x d tr x' b ctr r :
  bare_cr_chunk p = false -> bare_lf p PTrailer = false -> bare_cr_trailer p = false ->
  Chunked p x d tr x' -> cchunked eof hl x = BOk b ctr r -> b = d /\ r = x'.
Proof.
  intros Hbc Hbl Hbt HC H. unfold cchunked in H.
  destruct (chunk_run hl (ChHex []) x) as [[st os] r0] eqn:E.
  destruct st; try (destruct eof; discriminate); try discriminate.
  injection H as <- _ <-. exact (curl_chunked_agree p hl x d tr x' os r0 Hbc Hbl Hbt HC E).
Qed.
