(** * IV1088 (file DeltaCliText): what HAProxy writes for a response of nginx,
      as a client reads it

    [Strict m t s] ([DeltaRespText]): whatever stands behind it, the octets [t] are one
    response for a request with the method [m], by the strict grammar of
    RFC 9112, with the status [s].

    - [text_strict]: HAProxy's reader of a head ([RplyPart.opens]) took the
      head of a response of nginx.  Then what HAProxy writes for it, with any
      content of the length that was announced, is [Strict] for the method
      that nginx answered;
    - [read_strict]: the same of a response that HAProxy read whole
      ([HapProxy.reads_final]);
    - [cont_strict]: and of the bare 100.
    - [any_strict]: a response that was read whole, whichever way nginx wrote
      it: strict however HAProxy can write it.
    What is asked of HAProxy's part is what the step that writes asks
    ([HapProxy.out_ok]).  Statements on functions; no run is here.  No
    axiom. *)
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders.
From FvHttp Require Import Deviation ReqFwdSp.
From FvHttp Require HapReq HapResp HapFwd DowngradeAgree ReqFwdSp Mono HFReceive.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxOrigin NgxSide.
From DMHaproxy Require Import HapProxy.
From DMJoint Require HapCorr.
From IVLife Require HccClient RespText HapInterim HapRespSrc HccInterim HapRespOut.
From IVLife Require Import RplyLook RplyPart.
From IVDelta Require Import DeltaSeqRead DeltaChunkOut DeltaRespText DeltaMixRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module D := DMNginx.NgxSide.

(** ** What the head says, once more *)
Lemma head_of m r y h : O.resp_ok r -> (N.of_nat (length (O.r_body r)) <= ullong_max)%N -> m <> s_CONNECT -> opens m (O.resp_text m r ++ y) = Some h ->
  oh_why h = O.r_why r /\ oh_code h = O.r_code r /\ exists s, index_all false ix0r (O.resp_fields r) = Some (s, oh_fs h) /\ ix_te s = false /\
    if no_body m (O.r_code r) then O.resp_body m r = [] else ix_clen s = Some (N.of_nat (length (O.resp_body m r))).
Proof.
  intros Ok Le Nc H.
  assert (Tx : O.resp_text m r ++ y = s_HTTP11 ++ SP :: st_bytes (O.r_code r) ++ SP :: O.r_why r ++ CR :: LF :: (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y))
    by (unfold O.resp_text, msg_text; change field_line with ser_field_sp; repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc); reflexivity).
  pose proof (O.ro_code _ Ok) as Hc. pose proof (RespText.prun_line (O.r_code r) (O.r_why r) (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y) ltac:(lia) (O.ro_why _ Ok)) as P.
  unfold opens in H. rewrite Tx, P in H. destruct (hap_headers false ix0r _) as [s fs x2| |] eqn:Hh; try discriminate H.
  destruct (head_end _ _ _ _ _ (fields_ok r Ok) Hh) as (-> & Ix). destruct (fields_index r s fs Ok Le Ix) as (T & L).
  destruct (negb (HapResp.head_ok _ _ _ _)); [discriminate H|]. replace (O.r_code r <? 200) with false in H by (symmetry; apply Nat.ltb_ge; lia).
  assert (Q : oh_why h = O.r_why r /\ oh_code h = O.r_code r /\ oh_fs h = fs) by (repeat match type of H with context [if ?c then _ else _] => destruct c; try discriminate H | context [match ix_clen s with _ => _ end] => destruct (ix_clen s) end; injection H as <-; auto).
  destruct Q as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [exact Q2|]. exists s. rewrite Q3. split; [exact Ix|]. split; [exact T|].
  unfold no_body, O.resp_body, framed, O.no_body in *. replace ((100 <=? O.r_code r) && (O.r_code r <? 200)) with false by (symmetry; apply andb_false_iff; right; apply Nat.ltb_ge; lia). rewrite orb_false_r.
  destruct (bytes_eqb m s_HEAD); [reflexivity|]. cbn [orb]. destruct ((O.r_code r =? 204) || (O.r_code r =? 304)); [reflexivity|exact L].
Qed.
Theorem text_strict m r y h ka b : O.resp_ok r -> (N.of_nat (length (O.r_body r)) <= ullong_max)%N -> m <> s_CONNECT -> opens m (O.resp_text m r ++ y) = Some h ->
  length b = length (O.resp_body m r) -> out_ok (HapCorr.mr (whole h b)) -> Strict m (HapRespOut.hap_text ka (oh_why h) (whole h b)) (oh_code h).
Proof.
  intros Ok Le Nc H Lb Oo. destruct (head_of m r y h Ok Le Nc H) as (Ew & Ec & s & Ix & _ & Bd). apply HapCorr.same_ok in Oo.
  assert (Cn : bytes_eqb m s_CONNECT = false) by (destruct (bytes_eqb m s_CONNECT) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity]).
  assert (F : HapRespOut.Fits_m m (whole h b)).
  { unfold HapRespOut.Fits_m, whole. cbn. rewrite Ec. destruct (no_body m (O.r_code r)); [rewrite Bd in Lb; destruct b; [reflexivity|discriminate Lb]|].
    destruct (HapFwd.index_all_cl_out _ _ _ _ _ Ix) as (_ & X). specialize (X eq_refl). rewrite Bd in X. destruct X as (w & X1 & X2 & X3). exists w. split; [exact X1|].
    unfold cl_ok. replace (field_values s_content_length [(s_content_length, w)]) with [w] by reflexivity. apply andb_true_iff. split; [exact (proj2 (matchb_spec content_length w) X2)|]. apply Nat.eqb_eq. rewrite Nat2N.id in X3. exact (eq_trans X3 (eq_sym Lb)). }
  assert (W : RespText.reason_ok (oh_why h) = true) by (rewrite Ew; exact (O.ro_why _ Ok)).
  eexists _, _. split; [|intros rest; exact (HapRespOut.put_client_at ka m (oh_why h) (whole h b) Oo W F Cn false rest)]. reflexivity.
Qed.
Theorem read_strict q m r y t rest x v0 why c x0 ka : O.resp_ok r -> (N.of_nat (length (O.r_body r)) <= ullong_max)%N -> m <> s_CONNECT ->
  t ++ rest = O.resp_text m r ++ y -> reads_final q m t rest x -> HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v0 c why x0 -> out_ok x -> Strict m (final_text ka why x) (rp_code x).
Proof.
  intros Ok Le Nc Et Rf P Oo. rewrite <- (HapCorr.mr_ur x) in Rf. apply HapCorr.same_reads in Rf. destruct (reads_opens _ _ _ _ _ Rf) as [(h & n & Ho & Eb & Ex & Lt)|(h & Hh & Fr)].
  - destruct (opens_cut _ _ _ Ho) as (_ & _ & _ & _ & _ & _ & (v & w & Pw)). rewrite P in Pw. injection Pw as _ _ -> _. pose proof Ho as Ho1. rewrite Et in Ho1.
    destruct (opens_text _ _ _ _ Ok Le Nc Ho1) as (Bn & _). rewrite Eb in Bn. injection Bn as Bn.
    assert (Lb : length (firstn n (content h (t ++ rest))) = length (O.resp_body m r)).
    { destruct (opens_more _ _ _ [] Ho) as (_ & Lh & _). unfold content. rewrite length_firstn, length_skipn, <- Bn. rewrite length_app in *. lia. }
    assert (E : x = HapCorr.mr (whole h (firstn n (content h (t ++ rest))))) by (rewrite <- Ex; symmetry; apply HapCorr.mr_ur). rewrite E in Oo |- *.
    exact (text_strict m r y h ka _ Ok Le Nc Ho1 Lb Oo).
  - exfalso. destruct (head_more m t h rest Hh) as (Hh1 & _). rewrite Et in Hh1.
    assert (Tx : O.resp_text m r ++ y = s_HTTP11 ++ SP :: st_bytes (O.r_code r) ++ SP :: O.r_why r ++ CR :: LF :: (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y))
      by (unfold O.resp_text, msg_text; change field_line with ser_field_sp; repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc); reflexivity).
    pose proof (O.ro_code _ Ok) as Hc. pose proof (RespText.prun_line (O.r_code r) (O.r_why r) (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y) ltac:(lia) (O.ro_why _ Ok)) as P1.
    unfold head_at in Hh1. rewrite Tx, P1 in Hh1. destruct (hap_headers false ix0r _) as [s fs x2| |] eqn:Hs; try discriminate Hh1. destruct (head_end _ _ _ _ _ (fields_ok r Ok) Hs) as (-> & Ix). destruct (fields_index r s fs Ok Le Ix) as (T & _).
    injection Hh1 as <-. cbn [hd_frame] in Fr. unfold framing in Fr. rewrite T in Fr. repeat match type of Fr with context [if ?c then _ else _] => destruct c; try discriminate Fr | context [match ix_clen s with _ => _ end] => destruct (ix_clen s); try discriminate Fr end.
Qed.
Lemma spec_resp_accept p eof m x v rest c : spec_resp p eof m x = RAccept v rest c -> Response.Resp p eof m x v rest c.
Proof. unfold spec_resp. destruct (resp_exec p eof (S (length x)) m x) as [[r c0] r0|s| |] eqn:E; intros H; try discriminate H; try (destruct eof; discriminate H). injection H as <- <- <-. eapply resp_exec_sound. exact E. Qed.
Lemma cont_strict m : Strict m D.s100 100.
Proof.
  destruct (HccInterim.s100_client rstrict false m []) as (v & c & E & S). apply spec_resp_accept in E. exists v, c. split; [exact S|]. intros rest. exact (HccClient.resp_more _ _ _ _ _ _ rest E).
Qed.
(** Whichever way nginx wrote it, and whichever way HAProxy writes it. *)
Theorem any_strict q m r w y t rest x v0 why c x0 : O.resp_ok r -> Wtext m r w -> m <> s_CONNECT -> t ++ rest = w ++ y -> reads_final q m t rest x -> HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v0 c why x0 ->
  (forall ka, out_ok x -> Strict m (final_text ka why x) (rp_code x)) /\ (forall ka o, chk_ok x -> crun XSize o (rp_body x) [] XDone -> Strict m (chk_text ka why x ++ o) (rp_code x)).
Proof.
  intros Ok [Le ->|o K ->] Nc E Rf P; split.
  - intros ka Oo. exact (read_strict q m r y t rest x v0 why c x0 ka Ok Le Nc E Rf P Oo).
  - intros ka o Ck _. exfalso. exact (len_not_chk _ _ _ _ _ _ _ Ok E Rf Ck).
  - intros ka Oo. exfalso. exact (chk_not_out _ _ _ _ _ _ _ _ Ok E Rf Oo).
  - intros ka o' Ck Cr. apply chk_strict; auto; [|exact (kr_meth _ _ _ K)].
    unfold ngx_chk in E. rewrite E, <- app_assoc, ngx_text, (RespText.prun_line (O.r_code r) (O.r_why r) _ ltac:(pose proof (O.ro_code _ Ok); lia) (O.ro_why _ Ok)) in P. injection P as _ _ <- _. exact (O.ro_why _ Ok).
Qed.
