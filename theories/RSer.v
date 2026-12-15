(** * Serializing responses, and forwarding them (RFC 9112 §4–§6, RFC 9110 §7.6)

    The sender side of the response direction, mirroring [H1Ser] for
    requests.

    - [rser r] writes a response in the canonical form of a strict sender:
      "HTTP/1.1", a three-digit status code, single SP separators,
      "name:value" field lines, CRLF everywhere, and the content framed by
      Content-Length.
    - [rser_ok m r] says when [r], answering a request with method [m], can
      be written that way: version 1.1, status 100–999, the reason phrase
      in the grammar and without surrounding whitespace, every field line
      strict, no Transfer-Encoding, no trailers, and the framing of
      RFC 9112 §6.3: no content after a tunnel-opening or bodiless
      response (HEAD, 1xx, 204, 304; a Content-Length there is left as it
      is, as RFC 9110 §8.6 allows for HEAD and 304), otherwise exactly one
      Content-Length equal to the length of the content.  Without a
      Content-Length the response would be delimited by close, which a
      persistent connection cannot carry.
    - [rser_roundtrip]: a strict client reads [rser r] back as exactly
      [r] and stops right after it, whatever follows and whether or not
      the connection has closed; by [Resp_mono] so does every client
      profile ([rser_all_profiles]).

    [rfwd ps m r] is what an intermediary sends on after receiving [r]:
    hop-by-hop fields removed, re-framed by Content-Length, Via added,
    version HTTP/1.1.  [no_response_splitting_through_proxy]: whatever
    the front client's profile and whatever the upstream server's, the
    response read from the forwarded bytes has the same status and
    content, and ends where the forwarded response ends. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Response H1Ser.
Import ListNotations.

(** ** Status codes *)

Definition dg (k : nat) : byte := match Byte.of_nat (48 + k) with Some b => b | None => x30 end.

Definition st_bytes (st : nat) : bytes := [dg (st / 100); dg (st / 10 mod 10); dg (st mod 10)].

Lemma st_bytes_ok st : st < 1000 ->
  matches status_code (st_bytes st) /\ decimal_value (st_bytes st) = st.
Proof.
  intros H.
  assert (H1 : st / 100 < 10) by (apply Nat.Div0.div_lt_upper_bound; lia).
  destruct (digit_ok (st / 100) H1) as [Ma Va].
  destruct (digit_ok (st / 10 mod 10) (Nat.mod_upper_bound _ 10 ltac:(lia))) as [Mb Vb].
  destruct (digit_ok (st mod 10) (Nat.mod_upper_bound _ 10 ltac:(lia))) as [Mc Vc].
  fold (dg (st / 100)) in Ma, Va. fold (dg (st / 10 mod 10)) in Mb, Vb. fold (dg (st mod 10)) in Mc, Vc.
  split.
  - unfold st_bytes, status_code.
    change [dg (st / 100); dg (st / 10 mod 10); dg (st mod 10)]
      with ([dg (st / 100)] ++ [dg (st / 10 mod 10)] ++ [dg (st mod 10)]).
    apply MSeq; [exact Ma|]. apply MSeq; [exact Mb|exact Mc].
  - unfold decimal_value, st_bytes. cbn [fold_left]. rewrite Va, Vb, Vc.
    pose proof (Nat.div_mod_eq st 10). pose proof (Nat.div_mod_eq (st / 10) 10).
    assert (H3 : st / 10 / 10 = st / 100) by (rewrite Nat.Div0.div_div; reflexivity).
    rewrite H3 in H2. lia.
Qed.

(** ** The serializer *)

Definition rser (r : response) : bytes :=
  s_HTTP11 ++ SP :: st_bytes (rsp_status r) ++ SP :: rsp_reason r ++ CRLF_b ++
  flat_map ser_field (rsp_fields r) ++ CRLF_b ++ rsp_body r.

Definition bodiless (m : bytes) (st : nat) : bool := tunnel m st || no_body m st.

(** RFC 9110 §8.6 and §9.3.6: no Content-Length in a 1xx or 204
    response, nor in a 2xx answer to CONNECT. *)
Definition no_cl (m : bytes) (st : nat) : bool :=
  tunnel m st || ((100 <=? st) && (st <? 200)) || (st =? 204).

(** RFC 9110 §8.6: "a sender MUST NOT forward a message with a
    Content-Length header field value that does not match the ABNF
    above" (Content-Length = 1*DIGIT, one value). *)
Definition cl_fwd_ok (fs : list field) : bool :=
  let cls := field_values s_content_length fs in
  forallb (matchb content_length) cls && (length cls <=? 1).

Definition rframe_ok (m : bytes) (r : response) : bool :=
  if bodiless m (rsp_status r)
  then is_nil (rsp_body r) &&
       ((negb (no_cl m (rsp_status r)) || is_nil_list (field_values s_content_length (rsp_fields r))) &&
        cl_fwd_ok (rsp_fields r))
  else negb (is_nil_list (field_values s_content_length (rsp_fields r))) &&
       cl_ok (rsp_fields r) (rsp_body r).

Definition rser_ok (m : bytes) (r : response) : bool :=
  (fst (rsp_version r) =? 1) && (snd (rsp_version r) =? 1) &&
  (100 <=? rsp_status r) && (rsp_status r <? 600) &&
  matchb reason_phrase (rsp_reason r) && bytes_eqb (trim_lws (SP :: rsp_reason r)) (rsp_reason r) &&
  forallb field_ok (rsp_fields r) &&
  is_nil_list (field_values s_transfer_encoding (rsp_fields r)) &&
  is_nil_list (rsp_trailers r) && rframe_ok m r.

(** ** Round trip *)

Lemma lff_status : alpha_ok lff status_code = true. Proof. vm_compute. reflexivity. Qed.
Lemma lff_reason : alpha_ok lff reason_phrase = true. Proof. vm_compute. reflexivity. Qed.

Lemma cl_body fs body y :
  field_values s_transfer_encoding fs = [] -> cl_ok fs body = true ->
  Body strict 1 fs (body ++ y) body [] y false.
Proof.
  intros Hte Hcl. unfold cl_ok in Hcl.
  destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
  - destruct body; [|discriminate]. apply B_none; auto.
  - apply andb_true_iff in Hcl as [Hc Hn]. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn.
    eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
    + discriminate.
    + constructor; [exact Hc|constructor].
    + constructor; [exact Hn|constructor].
    + simpl. lia.
Qed.

Theorem rser_roundtrip m r eof y : rser_ok m r = true ->
  Resp rstrict eof m (rser r ++ y) r y
    (if tunnel m (rsp_status r) then CTunnel
     else if persistent 1 (rsp_fields r) then CKeep else CClose).
Proof.
  destruct r as [[maj minor] st rs fs body tr]. unfold rser_ok, rframe_ok. cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers fst snd].
  intros H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[Hmaj Hmin] Hlo] Hhi] Hr] Htr] Hfs] Hte] Htrl] Hfr].
  apply Nat.eqb_eq in Hmaj, Hmin. subst maj minor.
  apply Nat.leb_le in Hlo. apply Nat.ltb_lt in Hhi.
  apply matchb_spec in Hr. apply bytes_eqb_eq in Htr.
  apply is_nil_list_true in Htrl. subst tr. apply is_nil_list_true in Hte.
  destruct (st_bytes_ok st ltac:(lia)) as [Hs Hsv].
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  pose proof (SL_strict rstrict s_HTTP11 (st_bytes st) rs Hv Hs Hr) as HSL.
  rewrite Hsv, Htr in HSL. change (version_of s_HTTP11) with (1, 1) in HSL.
  assert (E : rser (mkResponse (1, 1) st rs fs body []) ++ y =
              (s_HTTP11 ++ SP :: st_bytes st ++ SP :: rs) ++ CR :: LF ::
              (flat_map ser_field fs ++ CRLF_b ++ body ++ y)).
  { unfold rser. cbn [rsp_status rsp_reason rsp_fields rsp_body].
    repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E.
  assert (HH : RHead rstrict ((s_HTTP11 ++ SP :: st_bytes st ++ SP :: rs) ++ CR :: LF ::
              (flat_map ser_field fs ++ CRLF_b ++ body ++ y)) (1, 1) st rs fs (body ++ y)).
  { eapply RH_intro; [|exact HSL|].
    - apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_version Hv)|].
      constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_status Hs)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_reason Hr)].
    - exact (ser_fields_ok fs None [] true (body ++ y) eq_refl Hfs). }
  unfold bodiless in Hfr. cbn [rsp_status rsp_body rsp_fields] in Hfr.
  destruct (tunnel m st) eqn:Etn; [|destruct (no_body m st) eqn:Enb]; simpl in Hfr.
  - apply andb_true_iff in Hfr as [Hfr _]. destruct body; [|discriminate].
    eapply Rs_intro; [exact HH|reflexivity|apply RB_tunnel; exact Etn|reflexivity].
  - apply andb_true_iff in Hfr as [Hfr _]. destruct body; [|discriminate].
    eapply Rs_intro; [exact HH|reflexivity|apply RB_nobody; assumption|].
    simpl. destruct (persistent 1 fs); [right; auto|left; reflexivity].
  - apply andb_true_iff in Hfr as [Hne Hcl].
    change CKeep with (if false then CClose else CKeep) at 1.
    eapply Rs_intro; [exact HH|reflexivity| |].
    + apply RB_framed; auto.
      * right. intros E'. rewrite E' in Hne. discriminate.
      * exact (cl_body fs body y Hte Hcl).
    + simpl. destruct (persistent 1 fs); [right; auto|left; reflexivity].
Qed.

Corollary rser_all_profiles rp m r eof y : rser_ok m r = true ->
  exists r' c, spec_resp rp eof m (rser r ++ y) = RAccept r' y c /\ rsp_sim r r'.
Proof.
  intros H. pose proof (rser_roundtrip m r eof y H) as Hc.
  exact (spec_resp_complete rp _ _ _ _ _ _ (Resp_mono rstrict rp (rprofile_le_strict rp) _ _ _ _ _ _ Hc)).
Qed.

(** ** Forwarding *)

(** A bodiless response (HEAD, 1xx, 204, 304) keeps the Content-Length
    the upstream sent, which describes the selected representation
    (RFC 9110 §8.6); everything else is re-framed. *)
Definition rfwd_fields (ps m : bytes) (r : response) : list field :=
  kept (conn_options (rsp_fields r)) (rsp_fields r) ++ [(s_via, via_value (rsp_version r) ps)] ++
  (if bodiless m (rsp_status r)
   then if no_cl m (rsp_status r) then [] else filter (fun f => bytes_eqb (lower (fst f)) s_content_length) (rsp_fields r)
   else [(s_Content_Length, dec (length (rsp_body r)))]).

Definition rfwd (ps m : bytes) (r : response) : response :=
  mkResponse (1, 1) (rsp_status r) (rsp_reason r) (rfwd_fields ps m r)
    (if bodiless m (rsp_status r) then [] else rsp_body r) [].

Lemma rfwd_no_te ps m r : field_values s_transfer_encoding (rfwd_fields ps m r) = [].
Proof.
  unfold rfwd_fields. rewrite !field_values_app, field_values_kept by (simpl; tauto).
  destruct (bodiless m (rsp_status r)); [|reflexivity].
  destruct (no_cl m (rsp_status r)); [reflexivity|].
  simpl. unfold field_values. induction (rsp_fields r) as [|[n v] fs IH]; [reflexivity|]. simpl.
  destruct (bytes_eqb (lower n) s_content_length) eqn:E; simpl; [|exact IH].
  apply bytes_eqb_eq in E. rewrite E. exact IH.
Qed.

Lemma field_values_filter_cl fs :
  field_values s_content_length (filter (fun f => bytes_eqb (lower (fst f)) s_content_length) fs) =
  field_values s_content_length fs.
Proof.
  unfold field_values. f_equal. induction fs as [|[n v] fs IH]; [reflexivity|]. cbn [filter fst].
  destruct (bytes_eqb (lower n) s_content_length) eqn:E; cbn [filter fst]; [rewrite E, IH; reflexivity|exact IH].
Qed.

(** The upstream's Content-Length is kept only on a bodiless response
    (HEAD, 304), and then it must be valid to be forwarded. *)
Lemma rfwd_frame_ok ps m r :
  (bodiless m (rsp_status r) = true -> cl_fwd_ok (rsp_fields r) = true) ->
  rframe_ok m (rfwd ps m r) = true.
Proof.
  intros Hcl.
  unfold rframe_ok, rfwd. cbn [rsp_status rsp_body rsp_fields].
  destruct (bodiless m (rsp_status r)) eqn:Eb.
  { specialize (Hcl eq_refl). cbn [is_nil andb].
    unfold cl_fwd_ok, rfwd_fields. rewrite Eb, !field_values_app, field_values_kept by (simpl; tauto).
    destruct (no_cl m (rsp_status r)) eqn:En; [reflexivity|].
    cbn [app negb orb andb]. rewrite field_values_filter_cl.
    replace (field_values s_content_length [(s_via, via_value (rsp_version r) ps)]) with (@nil bytes)
      by reflexivity. exact Hcl. }
  unfold cl_ok, rfwd_fields. rewrite Eb, !field_values_app, field_values_kept by (simpl; tauto).
  destruct (dec_ok (length (rsp_body r))) as [Hc Hv].
  remember (dec (length (rsp_body r))) as d eqn:Ed.
  simpl. apply matchb_spec in Hc. rewrite Hc, Hv, Nat.eqb_refl. reflexivity.
Qed.

(** What remains for [rser_ok] after forwarding is what the intermediary
    keeps from the upstream response: a status in range, a clean reason
    phrase, strict field lines. *)
Lemma rfwd_ser_ok ps m r :
  100 <= rsp_status r < 600 ->
  matchb reason_phrase (rsp_reason r) = true ->
  bytes_eqb (trim_lws (SP :: rsp_reason r)) (rsp_reason r) = true ->
  forallb field_ok (rfwd_fields ps m r) = true ->
  (bodiless m (rsp_status r) = true -> cl_fwd_ok (rsp_fields r) = true) ->
  rser_ok m (rfwd ps m r) = true.
Proof.
  intros [Hlo Hhi] Hr Ht Hf Hcl. pose proof (rfwd_frame_ok ps m r Hcl) as Hfr.
  unfold rser_ok. unfold rfwd at 1 2 3 4 5 6 7 8 9.
  cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_trailers fst snd].
  apply Nat.leb_le in Hlo. apply Nat.ltb_lt in Hhi.
  rewrite Hlo, Hhi, Hr, Ht, Hf, rfwd_no_te, Hfr. reflexivity.
Qed.

(** A response read from the upstream carries no content when its status
    and the request method say it has none. *)
Lemma Resp_bodiless rp eof m x r x' c :
  Resp rp eof m x r x' c -> bodiless m (rsp_status r) = true -> rsp_body r = [].
Proof.
  intros [x0 maj minor st rs fs x1 body tr x0' c0 c1 _ _ Hb _]. cbn [rsp_status rsp_body].
  unfold bodiless. intros Hbl. apply orb_true_iff in Hbl.
  destruct Hb; try reflexivity; destruct Hbl; congruence.
Qed.

Theorem no_response_splitting_through_proxy rp rq eof eof' m x r rest c ps y :
  Resp rp eof m x r rest c -> rser_ok m (rfwd ps m r) = true ->
  exists r' c', spec_resp rq eof' m (rser (rfwd ps m r) ++ y) = RAccept r' y c' /\
    rsp_status r' = rsp_status r /\ rsp_reason r' = rsp_reason r /\ rsp_body r' = rsp_body r.
Proof.
  intros HR Hok. destruct (rser_all_profiles rq m _ eof' y Hok) as (r' & c' & E & (_ & Hs & Hrs & _ & Hb & _)).
  exists r', c'. split; [exact E|]. unfold rfwd in Hs, Hrs, Hb. cbn [rsp_status rsp_reason rsp_body] in Hs, Hrs, Hb.
  split; [auto|]. split; [auto|].
  rewrite <- Hb. destruct (bodiless m (rsp_status r)) eqn:Eb; [|reflexivity].
  symmetry. exact (Resp_bodiless rp eof m x r rest c HR Eb).
Qed.
