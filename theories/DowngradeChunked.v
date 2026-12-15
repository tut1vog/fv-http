(** * Downgrade without smuggling: the chunked translation ([BfChunked])

    Gap 6 of [docs/modeling-gaps.md], the part [DowngradeAgree] left
    open.  At [BfChunked] the translator does not announce a length: it
    writes [Transfer-Encoding: chunked] and puts the DATA payload in one
    chunk, followed by the last chunk and (at [TrChunked]) the trailer
    section ([H2Trans.chunked_body]).  This is what a front end does when
    it starts forwarding before the request has ended.

    - [chunked_reads_one]: when the translated request is in the strict
      HTTP/1.1 grammar ([h1_ok_ch], computable), *every* back-end profile
      reads exactly that request -- method, target, version and content
      equal, fields and trailers up to SP runs -- and stops right after
      the last chunk's trailer section, whatever bytes follow.  The close
      flag is the one the fields announce: chunked framing never forces
      a close on HTTP/1.1 ([body_chunked_not_forced]).
    - [tagree_chk_chunked]: the checked translator agrees on every input,
      for every message profile and every back-end profile.
    - [trans_agree_h2_chunked], [trans_agree_h3_chunked]: the
      connection-level [Downgrade.TransAgreeSim] at [BfChunked].
    - [mixed_stream_clean]: a back-end connection may carry a mix of the
      two framings (a front end that buffers small requests and streams
      large ones); the back end still reads back the forwarded sequence.

    The chunk-size writer is [H2Trans.hex]; [h2hex_is_hex] shows it is
    [FwdSer.hex], so [FwdSer]'s facts about it apply. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Stream H1Ser Client FwdSer.
From FvHttp Require Import Downgrade H2Msg H2Trans Locality DowngradeAgree.
From FvHttp Require H3Msg.
Import ListNotations.

(** ** The translated request *)

Definition ch_trailers (t : tprofile) (q : h2req) : list field :=
  match tp_trailers t with TrChunked => q_trailers q | _ => [] end.

Definition ch_fields (t : tprofile) (q : h2req) : list field :=
  host_fields_of q ++ forwarded_fields t q ++ merged_fields t q
  ++ [(s_te, H2Trans.s_chunked)] ++ conn_fields t.

Definition ch_req (t : tprofile) (q : h2req) : request :=
  mkRequest (q_method q) (target t q) (1, 1) (ch_fields t q) (q_body q) (ch_trailers t q).

(** The chunked rendering of a request, "name: value" lines. *)
Definition ser_ch (f : request) : bytes :=
  req_method f ++ SP :: req_target f ++ SP :: s_HTTP11 ++ CRLF_b
  ++ flat_map lf (req_fields f) ++ CRLF_b ++ chunked_body (req_body f) (req_trailers f).

Theorem serialize_chunked t q :
  tp_body t = BfChunked -> serialize t q = ser_ch (ch_req t q).
Proof.
  intros Hb. unfold serialize, ser_ch, ch_req, ch_fields, ch_trailers. rewrite Hb. cbv zeta.
  cbn [req_method req_target req_fields req_body req_trailers].
  rewrite !flat_map_lf_app.
  assert (Hh : host_line q = flat_map lf (host_fields_of q)).
  { unfold host_line, host_fields_of. destruct (q_authority q); simpl; rewrite ?app_nil_r; reflexivity. }
  assert (Hc : conn_line t = flat_map lf (conn_fields t)).
  { unfold conn_line, conn_fields. destruct (tp_conn t); simpl; rewrite ?app_nil_r; reflexivity. }
  change (fun f : field => line (fst f) (snd f)) with lf.
  change (match tp_trailers t with TrMergeIfSafe => q_trailers q | _ => [] end) with (merged_fields t q).
  rewrite Hh, Hc. cbn [flat_map]. unfold lf at 4. cbn [fst snd]. rewrite app_nil_r.
  unfold CRLF_b, H2Trans.CRLF, s_http11, s_HTTP11.
  repeat (rewrite <- !app_assoc; cbn [app]). reflexivity.
Qed.

(** ** The chunk-size writer *)

Lemma hexdigits_hexs fuel : forall n, hexdigits fuel n = hexs fuel n.
Proof.
  induction fuel as [|fuel IH]; intros n; [reflexivity|]. cbn [hexdigits hexs].
  rewrite IH. reflexivity.
Qed.

Lemma h2hex_is_hex n : H2Trans.hex n = FwdSer.hex n.
Proof. apply hexdigits_hexs. Qed.

Lemma h2hex_ok : hx_ok H2Trans.hex.
Proof. intros n _. rewrite h2hex_is_hex. apply hex_ok. Qed.

(** ** Reading "name: value" lines back, at any position *)

Lemma flush_strict_sp_pos pos n v : field_ok (n, v) = true ->
  flush strict pos (Some (n, SP :: v)) = Some [(n, v)].
Proof.
  unfold field_ok. simpl. intros H. rewrite !andb_true_iff in H. destruct H as [[_ Hv] Ht].
  apply bytes_eqb_eq in Ht. apply matchb_spec in Hv.
  unfold flush, fvalue, frule.
  assert (Hn : nul_sp strict pos = false) by (destruct pos; reflexivity).
  assert (Hc : ctl_ok strict pos = false) by (destruct pos; reflexivity).
  rewrite Hn, Hc.
  rewrite (proj2 (matchb_spec _ _) (flr_sp v Hv)).
  change (trim (SP :: v)) with (trim v). rewrite Ht. reflexivity.
Qed.

Lemma ser_fields_sp_pos pos fs : forall cur o first z,
  flush strict pos cur = Some o -> forallb field_ok fs = true ->
  Fields strict pos cur first (flat_map lf fs ++ CRLF_b ++ z) (o ++ fs) z.
Proof.
  induction fs as [|[n v] fs IH]; intros cur o first z Hf Hok.
  - simpl. rewrite app_nil_r. eapply F_end; [|exact Hf].
    exact (pline_strict pos [] z (Forall_nil _)).
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hn Hfs].
    pose proof Hn as Hn'. unfold field_ok in Hn'. simpl in Hn'.
    rewrite !andb_true_iff in Hn'. destruct Hn' as [[Hname Hval] _].
    apply matchb_spec in Hname, Hval.
    match goal with |- Fields _ _ _ _ ?x _ _ =>
      replace x with ((n ++ COLON :: SP :: v) ++ CR :: LF :: (flat_map lf fs ++ CR :: LF :: z))
        by (cbn [flat_map]; unfold lf, line, COLON_SP, H2Trans.CRLF, CRLF_b; cbn [fst snd];
            repeat rewrite <- app_assoc; reflexivity)
    end.
    change (o ++ (n, v) :: fs) with (o ++ ([(n, v)] ++ fs)).
    eapply F_field.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_name Hname)|].
      constructor; [reflexivity|]. exact (alpha_ok_sound _ _ _ lff_flr (flr_sp v Hval)).
    + exact Hname.
    + exact Hf.
    + exact (IH _ _ false z (flush_strict_sp_pos pos n v Hn) Hfs).
Qed.

(** [FwdSer.chunk_roundtrip] for [H2Trans.chunked_body]: one data chunk
    (none if the content is empty), the last chunk, the trailers. *)
Theorem chunked_body_roundtrip body tr y : forallb field_ok tr = true ->
  Chunked strict (chunked_body body tr ++ y) body tr y.
Proof.
  intros Htr.
  assert (Hlast : Chunked strict ([x30] ++ H2Trans.CRLF ++ flat_map lf tr ++ H2Trans.CRLF ++ y) [] tr y).
  { assert (Hz : matches zeros [x30]) by (apply matchb_spec; reflexivity).
    apply (C_last strict _ (flat_map lf tr ++ CRLF_b ++ y) [x30] []).
    + rewrite app_nil_r. unfold H2Trans.CRLF, CRLF_b. cbn [app].
      apply (line_strict_chunk [x30]). constructor; [reflexivity|constructor].
    + exact Hz.
    + exact ext_nil.
    + change tr with ([] ++ tr) at 2. apply ser_fields_sp_pos; [reflexivity|exact Htr]. }
  unfold chunked_body.
  change (fun f : field => line (fst f) (snd f)) with lf.
  destruct body as [|b d].
  - cbn [length Nat.eqb app]. rewrite <- !app_assoc. exact Hlast.
  - cbn [length Nat.eqb].
    destruct (hex_ok (length (b :: d))) as [Hs Hv]. rewrite <- h2hex_is_hex in Hs, Hv.
    set (hs := H2Trans.hex (length (b :: d))) in *.
    set (rest := [x30] ++ H2Trans.CRLF ++ flat_map lf tr ++ H2Trans.CRLF ++ y) in *.
    match goal with |- Chunked _ ?x _ _ _ =>
      replace x with ((hs ++ []) ++ CR :: LF :: ((b :: d) ++ CR :: LF :: rest))
        by (unfold rest, hs, H2Trans.CRLF; rewrite app_nil_r; repeat (rewrite <- !app_assoc; cbn [app]);
            reflexivity)
    end.
    assert (Hc : Chunked strict ((hs ++ []) ++ CR :: LF :: ((b :: d) ++ CR :: LF :: rest))
                   ((b :: d) ++ []) tr y).
    { eapply C_chunk.
      + apply line_strict_chunk. rewrite app_nil_r. exact (alpha_ok_sound _ _ _ lff_chunk_size Hs).
      + exact Hs.
      + exact ext_nil.
      + rewrite Hv. simpl. lia.
      + symmetry. exact Hv.
      + reflexivity.
      + exact Hlast. }
    rewrite !app_nil_r in Hc. rewrite app_nil_r. exact Hc.
Qed.

(** ** The condition: the chunked rendering is in the strict grammar *)

Definition te_is_chunked (fs : list field) : bool :=
  match field_values s_transfer_encoding fs with
  | [v] => bytes_eqb v s_chunked
  | _ => false
  end.

Definition ch_ok (f : request) : bool :=
  matchb method_r (req_method f) && matchb request_target (req_target f) &&
  target_ok strict (req_method f) (req_target f) &&
  (fst (req_version f) =? 1) && (snd (req_version f) =? 1) &&
  forallb field_ok (req_fields f) && host_ok 1 (req_fields f) &&
  te_is_chunked (req_fields f) &&
  is_nil_list (field_values s_content_length (req_fields f)) &&
  forallb field_ok (req_trailers f) &&
  negb (bytes_eqb (req_method f) s_CONNECT).

Definition h1_ok_ch (t : tprofile) (q : h2req) : bool := ch_ok (ch_req t q).

Lemma te_is_chunked_values fs : te_is_chunked fs = true -> field_values s_transfer_encoding fs = [s_chunked].
Proof.
  unfold te_is_chunked. destruct (field_values s_transfer_encoding fs) as [|v [|w l]]; try discriminate.
  intros H. apply bytes_eqb_eq in H. subst v. reflexivity.
Qed.

Lemma te_chunked_elems' : list_elems [s_chunked] = [s_chunked].
Proof. vm_compute. reflexivity. Qed.

Theorem ser_ch_roundtrip f y : ch_ok f = true ->
  Req strict (ser_ch f ++ y) f y (negb (persistent 1 (req_fields f))).
Proof.
  destruct f as [m t [maj minor] fs body tr]. unfold ch_ok. cbn [req_method req_target req_version
    req_fields req_body req_trailers fst snd].
  intros H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[[Hm Ht] Htg] Hmaj] Hmin] Hfs] Hho] Hte] Hcl] Htr] Hcn].
  apply matchb_spec in Hm, Ht. apply Nat.eqb_eq in Hmaj, Hmin. subst maj minor.
  apply te_is_chunked_values in Hte. apply is_nil_list_true in Hcl.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  assert (Hbody : Body strict 1 fs (chunked_body body tr ++ y) body tr y false).
  { replace false with (negb (is_nil_list (field_values s_content_length fs)) || (1 =? 0))
      by (rewrite Hcl; reflexivity).
    apply B_chunked; rewrite ?Hte, ?te_chunked_elems'.
    + discriminate.
    + discriminate.
    + constructor; [apply matchb_spec; reflexivity|constructor].
    + reflexivity.
    + intros HH; exfalso; apply HH; exact Hcl.
    + discriminate.
    + intros HH; exfalso; apply HH; reflexivity.
    + cbn. discriminate.
    + cbn. discriminate.
    + apply chunked_body_roundtrip. exact Htr. }
  assert (E : ser_ch (mkRequest m t (1, 1) fs body tr) ++ y =
              (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF ::
              (flat_map lf fs ++ CRLF_b ++ chunked_body body tr ++ y)).
  { unfold ser_ch. cbn [req_method req_target req_fields req_body req_trailers].
    repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply R_intro.
  - eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict m t s_HTTP11 Hm Ht Hv).
    + exact (ser_fields_sp_ok fs None [] true (chunked_body body tr ++ y) eq_refl Hfs).
  - reflexivity.
  - exact Htg.
  - exact Hho.
  - exact (conn_noctl_fields fs Hfs).
  - unfold ReqBody. apply negb_true_iff in Hcn. rewrite Hcn. exact Hbody.
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 fs); [reflexivity|discriminate Hc].
Qed.

(** Chunked framing does not force a close on HTTP/1.1 when no
    Content-Length is present. *)
Lemma body_no_cl_not_forced p fs x b tr x' f :
  field_values s_content_length fs = [] -> Body p 1 fs x b tr x' f -> f = false.
Proof.
  intros Hcl H. destruct H; [rewrite Hcl; reflexivity|reflexivity|reflexivity].
Qed.

Lemma field_values_sim_nil nm fs fs' :
  fs_sim fs fs' -> field_values nm fs = [] -> field_values nm fs' = [].
Proof.
  intros H E. pose proof (field_values_sim nm _ _ H) as V. rewrite E in V.
  destruct (field_values nm fs'); [reflexivity|discriminate].
Qed.

(** What any back end reads from one chunked rendering. *)
Theorem ser_ch_read b r y : ch_ok r = true ->
  exists r', spec b (ser_ch r ++ y) = OAccept r' y (negb (persistent 1 (req_fields r)))
             /\ req_sim r r'.
Proof.
  intros Hok.
  destruct (spec_complete b _ _ _ _ (Req_mono strict b (profile_le_strict b) _ _ _ _
              (ser_ch_roundtrip r y Hok))) as (r' & c & E & Hs).
  exists r'. split; [|exact Hs]. rewrite E. f_equal.
  destruct (spec_close b _ _ _ _ E) as (x1 & forced & Hb & ->).
  destruct Hs as (Hm & _ & Hv & Hf & _ & _).
  assert (Hv1 : req_version r = (1, 1)).
  { unfold ch_ok in Hok. rewrite !andb_true_iff in Hok.
    destruct Hok as [[[[[[[[[[_ _] _] Hmaj] Hmin] _] _] _] _] _] _].
    apply Nat.eqb_eq in Hmaj, Hmin. destruct (req_version r); simpl in *; subst; reflexivity. }
  assert (Hcn : bytes_eqb (req_method r') s_CONNECT = false).
  { unfold ch_ok in Hok. rewrite !andb_true_iff in Hok. destruct Hok as [_ Hcn].
    rewrite <- Hm. apply negb_true_iff in Hcn. exact Hcn. }
  assert (Hcl : field_values s_content_length (req_fields r') = []).
  { unfold ch_ok in Hok. rewrite !andb_true_iff in Hok.
    destruct Hok as [[[_ Hcl] _] _]. apply is_nil_list_true in Hcl.
    exact (field_values_sim_nil _ _ _ Hf Hcl). }
  unfold ReqBody in Hb. rewrite Hcn in Hb. rewrite <- Hv, Hv1 in Hb. cbn [snd] in Hb.
  rewrite (body_no_cl_not_forced _ _ _ _ _ _ _ Hcl Hb).
  rewrite <- Hv, Hv1. cbn [snd orb]. rewrite (persistent_sim 1 _ _ Hf). reflexivity.
Qed.

(** ** One message *)

(** The general theorem at [BfChunked]: no condition on the back end's
    profile or on the message profile, any bytes may follow. *)
Theorem chunked_reads_one b t q y :
  tp_body t = BfChunked -> h1_ok_ch t q = true ->
  exists r, spec b (serialize t q ++ y) = OAccept r y (negb (persistent 1 (ch_fields t q)))
            /\ req_sim (ch_req t q) r.
Proof.
  intros Hb Hok. rewrite (serialize_chunked t q Hb).
  exact (ser_ch_read b (ch_req t q) y Hok).
Qed.

Corollary chunked_one_request b t q :
  tp_body t = BfChunked -> h1_ok_ch t q = true ->
  exists r, fst (stream b (serialize t q)) = [r] /\ req_sim (ch_req t q) r.
Proof.
  intros Hb Hok. destruct (chunked_reads_one b t q [] Hb Hok) as (r & E & Hs).
  rewrite app_nil_r in E. exists r. split; [exact (stream_single _ _ _ _ E)|exact Hs].
Qed.

Theorem tagree_on_clean_ch p t b fs data tr q :
  tp_body t = BfChunked -> accept p fs data tr = Some q -> h1_ok_ch t q = true ->
  agrees1 p t b fs data tr = true.
Proof.
  intros Hb Ha Hok. unfold agrees1, front_then_back. rewrite Ha.
  destruct (chunked_one_request b t q Hb Hok) as (r & -> & _). reflexivity.
Qed.

(** The checked translator, for either framing it may choose. *)
Definition clean (t : tprofile) (q : h2req) : bool :=
  match tp_body t with
  | BfClFromData => h1_ok t q
  | BfChunked => h1_ok_ch t q
  | BfClVerbatim => false
  end.

Definition front_then_back_clean (p : mprofile) (t : tprofile) (b : Profile)
  (fs : list field) (data : list bytes) (tr : list field)
  : option (list request * stop) :=
  match accept p fs data tr with
  | None => None
  | Some q => if clean t q then Some (stream b (serialize t q)) else None
  end.

Definition TAgreeClean (p : mprofile) (t : tprofile) (b : Profile) : Prop :=
  forall fs data tr,
    match front_then_back_clean p t b fs data tr with
    | None => True
    | Some r => exists x, fst r = [x]
    end.

(** Every message profile, every back-end profile, every input, both
    framings the RFC permits.  ([BfClVerbatim] is a deviation:
    [H2Trans.ex_cl_verbatim_smuggles].) *)
Theorem tagree_clean p t b : TAgreeClean p t b.
Proof.
  intros fs data tr. unfold front_then_back_clean.
  destruct (accept p fs data tr) as [q|]; [|exact I].
  destruct (clean t q) eqn:Hc; [|exact I]. unfold clean in Hc.
  destruct (tp_body t) eqn:Hb; try discriminate.
  - destruct (from_data_one_request b t q Hb Hc) as (r & -> & _). exists r. reflexivity.
  - destruct (chunked_one_request b t q Hb Hc) as (r & -> & _). exists r. reflexivity.
Qed.

Theorem tagree_chk_chunked p t b fs data tr :
  tp_body t = BfChunked ->
  match accept p fs data tr with
  | Some q => if h1_ok_ch t q then exists r, fst (stream b (serialize t q)) = [r] /\ req_sim (ch_req t q) r
              else True
  | None => True
  end.
Proof.
  intros Hb. destruct (accept p fs data tr) as [q|]; [|exact I].
  destruct (h1_ok_ch t q) eqn:Hok; [|exact I]. exact (chunked_one_request b t q Hb Hok).
Qed.

(** The baseline messages translate cleanly at [BfChunked] too. *)
Definition t_chunked : tprofile := mkTProfile TfOrigin RVerbatim TrChunked BfChunked CfNone TeDrop.

Example ex_post_chunked_clean :
  match accept p_loose fl_post_nocl [[x41; x42; x43; x44; x45]] [] with
  | Some q => h1_ok_ch t_chunked q
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example ex_post_chunked_agrees :
  match accept p_loose fl_post_nocl [[x41; x42; x43; x44; x45]] [] with
  | Some q => fst (stream lenient (serialize t_chunked q))
  | None => []
  end
  = [mkRequest [x50; x4f; x53; x54] [x2f] (1, 1)
       [([x68; x6f; x73; x74], [x61]); (s_te, H2Trans.s_chunked)]
       [x41; x42; x43; x44; x45] []].
Proof. vm_compute. reflexivity. Qed.

(** ** A whole connection *)

Definition fwd_ok_ch (t : tprofile) (q : h2req) : bool :=
  h1_ok_ch t q && persistent 1 (ch_fields t q).

Fixpoint forwarded_ch (acc : acceptor) (t : tprofile) (w : fconn) : list h2req :=
  match w with
  | [] => []
  | (fs, d, tr) :: w' =>
      match acc fs d tr with
      | Some q => if fwd_ok_ch t q then q :: forwarded_ch acc t w' else forwarded_ch acc t w'
      | None => forwarded_ch acc t w'
      end
  end.

Lemma forwarded_ch_ok acc t w : Forall (fun q => fwd_ok_ch t q = true) (forwarded_ch acc t w).
Proof.
  induction w as [|[[fs d] tr] w IH]; [constructor|]. simpl.
  destruct (acc fs d tr) as [q|]; [|exact IH].
  destruct (fwd_ok_ch t q) eqn:E; [constructor; assumption|exact IH].
Qed.

(** A forwarded request and the framing it was written with. *)
Inductive wframe := WLen | WChunk.

Definition ser_w (k : wframe) (r : request) : bytes :=
  match k with WLen => ser_sp r | WChunk => ser_ch r end.

Definition w_ok (k : wframe) (r : request) : bool :=
  match k with WLen => ser_ok r | WChunk => ch_ok r end.

Lemma ser_w_read b k r y : w_ok k r = true ->
  exists r', spec b (ser_w k r ++ y) = OAccept r' y (negb (persistent 1 (req_fields r)))
             /\ req_sim r r'.
Proof. destruct k; [apply ser_sp_read|apply ser_ch_read]. Qed.

Lemma ser_w_nonempty k r : 1 <= length (ser_w k r).
Proof. destruct k; unfold ser_w, ser_sp, ser_ch; rewrite length_app; simpl; lia. Qed.

Definition ser_ws (ws : list (wframe * request)) : bytes :=
  flat_map (fun kr => ser_w (fst kr) (snd kr)) ws.

Lemma ser_ws_length ws : length ws <= length (ser_ws ws).
Proof.
  induction ws as [|[k r] ws IH]; [simpl; lia|]. unfold ser_ws in *. cbn [flat_map fst snd].
  rewrite length_app. pose proof (ser_w_nonempty k r). simpl. lia.
Qed.

Lemma stream_fuel_mixed b : forall ws fuel,
  length ws < fuel ->
  Forall (fun kr => w_ok (fst kr) (snd kr) && persistent 1 (req_fields (snd kr)) = true) ws ->
  Forall2 req_sim (map snd ws) (fst (stream_fuel b fuel (ser_ws ws))).
Proof.
  induction ws as [|[k r] ws IH]; intros fuel Hf Hok.
  - destruct fuel as [|fuel]; [simpl in Hf; lia|]. cbn. constructor.
  - destruct fuel as [|fuel]; [simpl in Hf; lia|]. inversion Hok as [|? ? Hr Hrs]; subst.
    cbn [fst snd] in Hr. apply andb_true_iff in Hr as [Hs Hp].
    unfold ser_ws. cbn [flat_map stream_fuel fst snd map].
    destruct (ser_w_read b k r (ser_ws ws) Hs) as (r' & E & Hsim).
    fold (ser_ws ws). rewrite E, Hp. cbn [negb].
    destruct (stream_fuel b fuel (ser_ws ws)) as [l s] eqn:El. cbn [fst].
    constructor; [exact Hsim|]. specialize (IH fuel ltac:(simpl in Hf; lia) Hrs).
    rewrite El in IH. exact IH.
Qed.

(** One back-end connection that carries requests of either framing,
    each clean and persistent: any back end reads them back in order. *)
Theorem mixed_stream_clean b ws :
  Forall (fun kr => w_ok (fst kr) (snd kr) && persistent 1 (req_fields (snd kr)) = true) ws ->
  Forall2 req_sim (map snd ws) (fst (stream b (ser_ws ws))).
Proof.
  intros H. unfold stream. apply stream_fuel_mixed; [|exact H].
  pose proof (ser_ws_length ws). lia.
Qed.

(** *** The [Downgrade] query at [BfChunked] *)

Definition front_of_ch (acc : mprofile -> acceptor) (mp : XProfile -> mprofile)
  (x : XProfile) (w : fconn) : option (list request) :=
  Some (map (ch_req (tprof x)) (forwarded_ch (acc (mp x)) (tprof x) w)).

Definition ser_of_ch (x : XProfile) (r : request) : bytes := ser_ch r.

Lemma tprof_body_ch (x : XProfile) :
  x (XT TBodyFraming) = @Rfc (XT TBodyFraming) BfChunked -> tp_body (tprof x) = BfChunked.
Proof. intros H. unfold tprof. cbn [tp_body]. rewrite H. reflexivity. Qed.

Theorem ser_of_ch_is_serialize x q :
  tp_body (tprof x) = BfChunked ->
  ser_of_ch x (ch_req (tprof x) q) = serialize (tprof x) q.
Proof. intros H. symmetry. exact (serialize_chunked _ _ H). Qed.

Theorem trans_agree_ch_of acc mp d : TransAgreeSim fconn (front_of_ch acc mp) ser_of_ch d.
Proof.
  intros w ms Hf. unfold front_of_ch in Hf. injection Hf as <-.
  set (qs := forwarded_ch (acc (mp (d_front d))) (tprof (d_front d)) w).
  pose proof (forwarded_ch_ok (acc (mp (d_front d))) (tprof (d_front d)) w) as H. fold qs in H.
  pose proof (mixed_stream_clean (d_back d) (map (fun q => (WChunk, ch_req (tprof (d_front d)) q)) qs)) as M.
  rewrite map_map in M. cbn [snd] in M.
  replace (serialize_all ser_of_ch (d_front d) (map (ch_req (tprof (d_front d))) qs))
    with (ser_ws (map (fun q => (WChunk, ch_req (tprof (d_front d)) q)) qs)).
  - apply M. apply Forall_map. eapply Forall_impl; [|exact H]. intros q Hq. exact Hq.
  - unfold ser_ws, serialize_all, ser_of_ch. rewrite flat_map_concat_map, !map_map. reflexivity.
Qed.

Definition front_h2_ch := front_of_ch accept mprof_h2.
Definition front_h3_ch := front_of_ch H3Msg.h3_accept mprof_h3.

(** HTTP/2 -> HTTP/1.1 at [BfChunked], on a whole connection.  Unlike
    [DowngradeAgree.trans_agree_h2] there is no hypothesis on the
    deployment's body framing: [front_of_ch] always writes chunked, and
    [ser_of_ch_is_serialize] says that is [H2Trans.serialize] exactly
    when the deployment's [TBodyFraming] is [BfChunked]. *)
Theorem trans_agree_h2_chunked d : TransAgreeSim fconn front_h2_ch ser_of_ch d.
Proof. apply trans_agree_ch_of. Qed.

Theorem trans_agree_h3_chunked d : TransAgreeSim fconn front_h3_ch ser_of_ch d.
Proof. apply trans_agree_ch_of. Qed.

Theorem route_agree_h2_chunked d : RouteAgree fconn front_h2_ch ser_of_ch req_target d.
Proof.
  apply trans_agree_sim_gives_route; [|exact (trans_agree_ch_of _ _ d)].
  intros r r' (_ & Ht & _). exact Ht.
Qed.

Theorem route_agree_h3_chunked d : RouteAgree fconn front_h3_ch ser_of_ch req_target d.
Proof.
  apply trans_agree_sim_gives_route; [|exact (trans_agree_ch_of _ _ d)].
  intros r r' (_ & Ht & _). exact Ht.
Qed.
