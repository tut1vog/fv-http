(** * Downgrade without smuggling: the general theorems

    Gap 6 of [docs/modeling-gaps.md].  [H2Trans] and [H2Stream] computed
    examples; this file proves the general statements they were examples
    of.

    - [from_data_reads_one]: with the content-length recomputed from the
      DATA frames ([BfClFromData]) and the front end checking the
      content-length at the end of the message ([ClAtEnd], i.e.
      [H2Msg.accept]), every HTTP/1.1 back end, whatever its profile,
      reads exactly the translated request from the translated bytes
      and stops right after them, for any bytes that follow.  The one
      condition is [h1_ok]: the translated request is in the strict
      HTTP/1.1 grammar ([H1Ser.ser_ok]).  It is computable, and a
      translator can check it before writing.
    - [tagree_on_clean], [tagree_chk_from_data]: the single-message
      query [Locality.TAgree] read off it.  The checked translator
      ([front_then_back_chk], which refuses a message whose rendering is
      not [h1_ok]) agrees on every input, for every message profile and
      every back-end profile: the universal form of
      [H2Trans.ex_cl_from_data_does_not_smuggle].
    - [trans_agree_h2], [trans_agree_h3]: the connection-level query
      [Downgrade.TransAgree], with [Downgrade.d_front] read off the
      catalogue: the streams of one HTTP/2 connection (or the request
      streams of one HTTP/3 connection), multiplexed onto one HTTP/1.1
      back-end connection, come out of the back end as exactly the
      sequence the front end forwarded.  Exactly up to SP runs in field
      values ([SpRun.req_sim]), which is the only latitude
      [Ambiguity.req_unique] leaves between HTTP/1.1 profiles; method,
      target, version and content are equal.
    - [route_agree_h2], [route_agree_h3]: the [Downgrade.RouteAgree]
      instances.  [witness3_refuted]: candidate witness 3 of
      [docs/h2-h3-design.md] §7 does not exist in the formalized
      fragment -- every HTTP/1.1 profile, and the nginx and HAProxy
      models, refuse [GET /a /b HTTP/1.1] rather than route it to [/a].
    - The response direction: [up_translate] turns an HTTP/1.1 response
      into an HTTP/2 (or HTTP/3) response field list, and
      [up_translate_accepted] shows the client side accepts it with the
      status and content unchanged.

    Scope: the [BfClFromData] framing.  [BfClVerbatim] is a deviation
    with a computed smuggling witness ([H2Trans.ex_cl_verbatim_smuggles]);
    [ClProgressive] is not a [TransAgree] question at all, since what it
    sends is not a function of the messages the front end accepted
    ([H2Stream.ex_progressive_smuggles]); [BfChunked] is in [DowngradeChunked],
    and the translator that does not check [h1_ok] in [DowngradeUnchecked]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Stream H1Ser Client.
From FvHttp Require Import Downgrade H2Msg H2Trans Locality H2Resp.
From FvHttp Require H3Msg NgxReq HapReq.
Import ListNotations.

(** ** The translated request

    What [H2Trans.serialize] writes at [BfClFromData], as a [request]:
    Host from [:authority], the forwarded fields, the merged trailers
    (only under [TrMergeIfSafe]), the recomputed content-length and the
    connection field. *)
Definition lf (f : field) : bytes := line (fst f) (snd f).

Definition host_fields_of (q : h2req) : list field :=
  match q_authority q with
  | Some a => [(H2Trans.s_host, a)]
  | None => []
  end.

Definition merged_fields (t : tprofile) (q : h2req) : list field :=
  match tp_trailers t with
  | TrMergeIfSafe => q_trailers q
  | _ => []
  end.

Definition conn_fields (t : tprofile) : list field :=
  match tp_conn t with
  | CfClose => [(s_conn, H2Trans.s_close)]
  | CfKeepAlive => [(s_conn, H2Trans.s_keepalive)]
  | CfNone => []
  end.

Definition h1_fields (t : tprofile) (q : h2req) : list field :=
  host_fields_of q ++ forwarded_fields t q ++ merged_fields t q
  ++ [(s_cl, H2Trans.dec (length (q_body q)))] ++ conn_fields t.

Definition h1_req (t : tprofile) (q : h2req) : request :=
  mkRequest (q_method q) (target t q) (1, 1) (h1_fields t q) (q_body q) [].

(** [H1Ser.ser] with "name: value" field lines, the form [H2Trans.line]
    writes. *)
Definition ser_sp (f : request) : bytes :=
  req_method f ++ SP :: req_target f ++ SP :: s_HTTP11 ++ CRLF_b
  ++ flat_map lf (req_fields f) ++ CRLF_b ++ req_body f.

Lemma flat_map_lf_app a b : flat_map lf (a ++ b) = flat_map lf a ++ flat_map lf b.
Proof. apply flat_map_app. Qed.

Theorem serialize_from_data t q :
  tp_body t = BfClFromData -> serialize t q = ser_sp (h1_req t q).
Proof.
  intros Hb. unfold serialize, ser_sp, h1_req, h1_fields. rewrite Hb. cbv zeta.
  cbn [req_method req_target req_fields req_body].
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

(** ** Reading "name: value" lines back *)

Lemma flr_sp v : matches field_line_rest v -> matches field_line_rest (SP :: v).
Proof.
  unfold field_line_rest, field_line_rest_g. intros H.
  inversion H as [| | a b u w Hu Hw E| | | |]; subst.
  change (SP :: u ++ w) with (([SP] ++ u) ++ w). constructor; [|exact Hw].
  apply MStarCons; [|exact Hu]. apply MAltL. apply MRange. vm_compute. lia.
Qed.

Lemma flush_strict_field_sp n v : field_ok (n, v) = true ->
  flush strict PFields (Some (n, SP :: v)) = Some [(n, v)].
Proof.
  unfold field_ok. simpl. intros H. rewrite !andb_true_iff in H. destruct H as [[_ Hv] Ht].
  apply bytes_eqb_eq in Ht. apply matchb_spec in Hv.
  unfold flush, fvalue, frule. simpl.
  rewrite (proj2 (matchb_spec _ _) (flr_sp v Hv)).
  change (trim (SP :: v)) with (trim v). rewrite Ht. reflexivity.
Qed.

Lemma ser_fields_sp_ok fs : forall cur o first z,
  flush strict PFields cur = Some o -> forallb field_ok fs = true ->
  Fields strict PFields cur first (flat_map lf fs ++ CRLF_b ++ z) (o ++ fs) z.
Proof.
  induction fs as [|[n v] fs IH]; intros cur o first z Hf Hok.
  - simpl. rewrite app_nil_r. eapply F_end; [|exact Hf].
    exact (pline_strict PFields [] z (Forall_nil _)).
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
    + exact (IH _ _ false z (flush_strict_field_sp n v Hn) Hfs).
Qed.

(** [H1Ser.ser_roundtrip] for [ser_sp]. *)
Theorem ser_sp_roundtrip f y : ser_ok f = true ->
  Req strict (ser_sp f ++ y) f y (negb (persistent 1 (req_fields f))).
Proof.
  destruct f as [m t [maj minor] fs body tr]. unfold ser_ok. simpl.
  intros H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[[Hm Ht] Htg] Hmaj] Hmin] Hfs] Hho] Hte] Htr] Hcl] Hcn].
  apply matchb_spec in Hm, Ht. apply Nat.eqb_eq in Hmaj, Hmin. subst maj minor.
  apply is_nil_list_true in Htr. subst tr.
  apply is_nil_list_true in Hte.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  assert (Hbody : Body strict 1 fs (body ++ y) body [] y false).
  { unfold cl_ok in Hcl. destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Ecl;
      try discriminate.
    - destruct body; [|discriminate]. apply B_none; auto.
    - apply andb_true_iff in Hcl as [Hc Hn]. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn.
      eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
      + discriminate.
      + constructor; [exact Hc|constructor].
      + constructor; [exact Hn|constructor].
      + simpl. lia. }
  assert (E : ser_sp (mkRequest m t (1, 1) fs body []) ++ y =
              (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF :: (flat_map lf fs ++ CRLF_b ++ body ++ y)).
  { unfold ser_sp. cbn [req_method req_target req_fields req_body].
    repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E.
  eapply R_intro.
  - eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict m t s_HTTP11 Hm Ht Hv).
    + exact (ser_fields_sp_ok fs None [] true (body ++ y) eq_refl Hfs).
  - reflexivity.
  - exact Htg.
  - exact Hho.
  - exact (conn_noctl_fields fs Hfs).
  - unfold ReqBody. destruct (bytes_eqb m s_CONNECT) eqn:Ec; [|exact Hbody].
    try rewrite Ec in Hcn. simpl in Hcn. destruct body; [|discriminate Hcn].
    repeat split; [reflexivity..|]. exact (Body_framing _ _ _ _ _ _ _ _ Hbody).
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 fs); [reflexivity|discriminate].
Qed.

(** What any back end reads from one translated request, and the close
    flag it reports: [Client.ser_read] for [ser_sp]. *)
Theorem ser_sp_read b r y : ser_ok r = true ->
  exists r', spec b (ser_sp r ++ y) = OAccept r' y (negb (persistent 1 (req_fields r)))
             /\ req_sim r r'.
Proof.
  intros Hok.
  destruct (spec_complete b _ _ _ _ (Req_mono strict b (profile_le_strict b) _ _ _ _
              (ser_sp_roundtrip r y Hok))) as (r' & c & E & Hs).
  exists r'. split; [|exact Hs]. rewrite E. f_equal.
  destruct (spec_close b _ _ _ _ E) as (x1 & forced & Hb & ->).
  destruct Hs as (_ & _ & Hv & Hf & _ & _).
  assert (Hv1 : req_version r = (1, 1)).
  { unfold ser_ok in Hok. rewrite !andb_true_iff in Hok.
    destruct Hok as [[[[[[[[[[_ _] _] Hmaj] Hmin] _] _] _] _] _] _].
    apply Nat.eqb_eq in Hmaj, Hmin. destruct (req_version r); simpl in *; subst; reflexivity. }
  assert (Hte : field_values s_transfer_encoding (req_fields r') = []).
  { unfold ser_ok in Hok. rewrite !andb_true_iff in Hok.
    destruct Hok as [[[[[[[[[[_ _] _] _] _] _] _] Hte] _] _] _]. apply is_nil_list_true in Hte.
    pose proof (field_values_sim s_transfer_encoding _ _ Hf) as V. rewrite Hte in V.
    destruct (field_values s_transfer_encoding (req_fields r')); [reflexivity|discriminate]. }
  rewrite (ReqBody_no_te_forced _ _ _ _ _ _ _ _ _ Hte Hb). rewrite <- Hv, Hv1. simpl.
  rewrite (persistent_sim 1 _ _ Hf). reflexivity.
Qed.

(** ** One message: [BfClFromData] + [ClAtEnd]

    The condition under which the translation is the strict rendering of
    a request. *)
Definition h1_ok (t : tprofile) (q : h2req) : bool := ser_ok (h1_req t q).

(** The general theorem.  No condition on the back end's profile, none
    on the front end's message profile (the message need not even come
    from [accept]), and any bytes [y] may follow on the connection: the
    back end takes the translated request and stops exactly at [y]. *)
Theorem from_data_reads_one b t q y :
  tp_body t = BfClFromData -> h1_ok t q = true ->
  exists r, spec b (serialize t q ++ y) = OAccept r y (negb (persistent 1 (h1_fields t q)))
            /\ req_sim (h1_req t q) r.
Proof.
  intros Hb Hok. rewrite (serialize_from_data t q Hb).
  exact (ser_sp_read b (h1_req t q) y Hok).
Qed.

Lemma stream_single b x r c : spec b x = OAccept r [] c -> fst (stream b x) = [r].
Proof.
  intros E. unfold stream. cbn [stream_fuel]. rewrite E.
  destruct c; [reflexivity|]. destruct (length x); reflexivity.
Qed.

Corollary from_data_one_request b t q :
  tp_body t = BfClFromData -> h1_ok t q = true ->
  exists r, fst (stream b (serialize t q)) = [r] /\ req_sim (h1_req t q) r.
Proof.
  intros Hb Hok. destruct (from_data_reads_one b t q [] Hb Hok) as (r & E & Hs).
  rewrite app_nil_r in E. exists r. split; [exact (stream_single _ _ _ _ E)|exact Hs].
Qed.

(** [Locality.TAgree] holds on every message whose translation is clean. *)
Theorem tagree_on_clean p t b fs data tr q :
  tp_body t = BfClFromData -> accept p fs data tr = Some q -> h1_ok t q = true ->
  agrees1 p t b fs data tr = true.
Proof.
  intros Hb Ha Hok. unfold agrees1, front_then_back. rewrite Ha.
  destruct (from_data_one_request b t q Hb Hok) as (r & -> & _). reflexivity.
Qed.

(** The checked translator: it refuses (answers the client itself, and
    sends nothing to the back end) a message whose HTTP/1.1 rendering is
    not in the strict grammar. *)
Definition front_then_back_chk (p : mprofile) (t : tprofile) (b : Profile)
  (fs : list field) (data : list bytes) (tr : list field)
  : option (list request * stop) :=
  match accept p fs data tr with
  | None => None
  | Some q => if h1_ok t q then Some (stream b (serialize t q)) else None
  end.

Definition agrees1_chk (p : mprofile) (t : tprofile) (b : Profile)
  (fs : list field) (data : list bytes) (tr : list field) : bool :=
  match front_then_back_chk p t b fs data tr with
  | None => true
  | Some r => match fst r with [_] => true | _ => false end
  end.

Definition TAgreeChk (p : mprofile) (t : tprofile) (b : Profile) : Prop :=
  forall fs data tr, agrees1_chk p t b fs data tr = true.

(** The universal theorem: every message profile, every back-end
    profile, every input. *)
Theorem tagree_chk_from_data p t b :
  tp_body t = BfClFromData -> TAgreeChk p t b.
Proof.
  intros Hb fs data tr. unfold agrees1_chk, front_then_back_chk.
  destruct (accept p fs data tr) as [q|] eqn:Ha; [|reflexivity].
  destruct (h1_ok t q) eqn:Hok; [|reflexivity].
  destruct (from_data_one_request b t q Hb Hok) as (r & -> & _). reflexivity.
Qed.

(** The check only removes inputs: where it passes, the checked and the
    unchecked translator write the same bytes. *)
Theorem chk_refines p t b fs data tr r :
  front_then_back_chk p t b fs data tr = Some r -> front_then_back p t b fs data tr = Some r.
Proof.
  unfold front_then_back_chk, front_then_back.
  destruct (accept p fs data tr) as [q|]; [|discriminate]. destruct (h1_ok t q); [exact (fun H => H)|discriminate].
Qed.

(** The baseline messages of [H2Trans] are clean, so the check does not
    refuse ordinary traffic. *)
Example ex_get_clean :
  match accept p_loose fl_get [] [] with Some q => h1_ok t_base q | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Example ex_post_clean :
  match accept p_loose fl_post_nocl [[x41; x42; x43; x44; x45]] [] with
  | Some q => h1_ok t_base q
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** What the check is for.  A request without [:authority] is accepted
    by HTTP/2 (RFC 9113 §8.3.1 makes it optional), but its translation
    has no Host, and an HTTP/1.1 back end must answer 400 (RFC 9112
    §3.2).  The unchecked query counts that as a disagreement; the
    checked translator refuses it on the front end's side. *)
Definition fl_get_noauth : list field :=
  [(pname PkMethod, s_get); (pname PkScheme, [x68; x74; x74; x70]); (pname PkPath, [x2f])].

Example ex_no_authority_rejected :
  front_then_back p_strict t_base strict fl_get_noauth [] [] = Some ([], SReject 400)
  /\ front_then_back_chk p_strict t_base strict fl_get_noauth [] [] = None.
Proof. split; vm_compute; reflexivity. Qed.

(** ** A whole connection

    The streams of one front-end connection, after the wire and field
    layers ([Locality.pipeline] shows those two are profile-free), in
    the order the front end forwards them.  A stream the message layer
    rejects, or whose translation fails the check, is answered by the
    front end and not forwarded; the others go to one back-end
    connection, one after the other. *)
Definition fconn := list (list field * list bytes * list field).

Definition acceptor := list field -> list bytes -> list field -> option h2req.

(** Forwarded: clean, and persistent -- a translation that announces
    [Connection: close] ([CfClose]) cannot share the back-end connection
    with the next stream. *)
Definition fwd_ok (t : tprofile) (q : h2req) : bool :=
  h1_ok t q && persistent 1 (h1_fields t q).

Fixpoint forwarded (acc : acceptor) (t : tprofile) (w : fconn) : list h2req :=
  match w with
  | [] => []
  | (fs, d, tr) :: w' =>
      match acc fs d tr with
      | Some q => if fwd_ok t q then q :: forwarded acc t w' else forwarded acc t w'
      | None => forwarded acc t w'
      end
  end.

Lemma forwarded_ok acc t w : Forall (fun q => fwd_ok t q = true) (forwarded acc t w).
Proof.
  induction w as [|[[fs d] tr] w IH]; [constructor|]. simpl.
  destruct (acc fs d tr) as [q|]; [|exact IH].
  destruct (fwd_ok t q) eqn:E; [constructor; assumption|exact IH].
Qed.

(** The core lemma: any back end reads a concatenation of clean,
    persistent requests back one by one. *)
Lemma stream_fuel_clean b : forall rs fuel,
  length rs < fuel ->
  Forall (fun r => ser_ok r && persistent 1 (req_fields r) = true) rs ->
  Forall2 req_sim rs (fst (stream_fuel b fuel (flat_map ser_sp rs))).
Proof.
  induction rs as [|r rs IH]; intros fuel Hf Hok.
  - destruct fuel as [|fuel]; [lia|]. cbn. constructor.
  - destruct fuel as [|fuel]; [lia|]. inversion Hok as [|? ? Hr Hrs]; subst.
    apply andb_true_iff in Hr as [Hs Hp].
    cbn [flat_map stream_fuel].
    destruct (ser_sp_read b r (flat_map ser_sp rs) Hs) as (r' & E & Hsim).
    rewrite E, Hp. cbn [negb].
    destruct (stream_fuel b fuel (flat_map ser_sp rs)) as [l s] eqn:El. cbn [fst].
    constructor; [exact Hsim|]. specialize (IH fuel ltac:(simpl in Hf; lia) Hrs).
    rewrite El in IH. exact IH.
Qed.

Lemma ser_sp_nonempty r : 1 <= length (ser_sp r).
Proof. unfold ser_sp. rewrite length_app. simpl. lia. Qed.

Lemma flat_map_ser_sp_length rs : length rs <= length (flat_map ser_sp rs).
Proof.
  induction rs as [|r rs IH]; [simpl; lia|]. cbn [flat_map]. rewrite length_app.
  pose proof (ser_sp_nonempty r). simpl. lia.
Qed.

Theorem stream_clean b rs :
  Forall (fun r => ser_ok r && persistent 1 (req_fields r) = true) rs ->
  Forall2 req_sim rs (fst (stream b (flat_map ser_sp rs))).
Proof.
  intros H. unfold stream. apply stream_fuel_clean; [|exact H].
  pose proof (flat_map_ser_sp_length rs). lia.
Qed.


(** ** The catalogue's profile, read as the layers' profiles

    A [Downgrade.XProfile] gives each point an RFC value, a deviation or
    an opaque tag.  The message layer has no semantics for deviations,
    so a point that does not hold an RFC value is read as the loosest
    one; the theorems below hold for every message profile, so nothing
    depends on that reading. *)
Definition mprof_h2 (x : XProfile) : mprofile :=
  mkMProfile
    (match x (XH2 H2FieldNameValidation) with Rfc c => c | _ => VMinimal end)
    (match x (XH2 H2FieldValueValidation) with Rfc c => c | _ => VMinimal end)
    (match x (XH2 H2PseudoValueValidation) with Rfc c => c | _ => PlFieldValue end)
    (match x (XH2 H2HostAuthorityCheck) with Rfc c => c | _ => false end).

(** HTTP/3 has one validation point for names and values. *)
Definition mprof_h3 (x : XProfile) : mprofile :=
  let l := match x (XH3 H3FieldValidation) with Rfc c => c | _ => VMinimal end in
  mkMProfile l l
    (match x (XH3 H3PseudoValueValidation) with Rfc c => c | _ => PlFieldValue end)
    (match x (XH3 H3AuthorityHostAgree) with Rfc c => c | _ => false end).

Definition tprof (x : XProfile) : tprofile :=
  mkTProfile
    (match x (XT TTargetForm) with Rfc c => c | _ => TfOrigin end)
    (match x (XT TPathReencode) with Rfc c => c | _ => RVerbatim end)
    (match x (XT TTrailers) with Rfc c => c | _ => TrDiscard end)
    (match x (XT TBodyFraming) with Rfc c => c | _ => BfClVerbatim end)
    (match x (XT TConnectionFields) with Rfc c => c | _ => CfNone end)
    (match x (XT TTeTrailers) with Rfc c => c | _ => TeDrop end).

(** ** The [Downgrade] queries, instantiated

    [front_of acc x w]: the requests the back end should see, i.e. the
    translations of the forwarded streams.  [ser_of]: the bytes written
    for one of them.  By [serialize_from_data], at [BfClFromData] these
    bytes are exactly [H2Trans.serialize] of the stream's message. *)
Definition front_of (acc : mprofile -> acceptor) (mp : XProfile -> mprofile)
  (x : XProfile) (w : fconn) : option (list request) :=
  Some (map (h1_req (tprof x)) (forwarded (acc (mp x)) (tprof x) w)).

Definition ser_of (x : XProfile) (r : request) : bytes := ser_sp r.

Lemma serialize_all_flat x ms : serialize_all ser_of x ms = flat_map ser_sp ms.
Proof.
  unfold serialize_all, ser_of. induction ms as [|m ms IH]; [reflexivity|].
  simpl. rewrite IH. reflexivity.
Qed.

Theorem ser_of_is_serialize x q :
  tp_body (tprof x) = BfClFromData ->
  ser_of x (h1_req (tprof x) q) = serialize (tprof x) q.
Proof. intros H. symmetry. exact (serialize_from_data _ _ H). Qed.

Definition front_h2 := front_of accept mprof_h2.
Definition front_h3 := front_of H3Msg.h3_accept mprof_h3.

Lemma tprof_body (x : XProfile) : x (XT TBodyFraming) = @Rfc (XT TBodyFraming) BfClFromData -> tp_body (tprof x) = BfClFromData.
Proof. intros H. unfold tprof. cbn [tp_body]. rewrite H. reflexivity. Qed.

Theorem trans_agree_of acc mp d :
  d_front d (XT TBodyFraming) = @Rfc (XT TBodyFraming) BfClFromData ->
  TransAgreeSim fconn (front_of acc mp) ser_of d.
Proof.
  intros Hb w ms Hf. unfold front_of in Hf. injection Hf as <-.
  rewrite serialize_all_flat.
  apply stream_clean.
  pose proof (forwarded_ok (acc (mp (d_front d))) (tprof (d_front d)) w) as H.
  apply Forall_map. eapply Forall_impl; [|exact H]. intros q Hq. exact Hq.
Qed.

(** HTTP/2 -> HTTP/1.1 on a whole connection. *)
Theorem trans_agree_h2 d :
  d_front d (XT TBodyFraming) = @Rfc (XT TBodyFraming) BfClFromData -> TransAgreeSim fconn front_h2 ser_of d.
Proof. apply trans_agree_of. Qed.

(** HTTP/3 -> HTTP/1.1: the same statement.  [H3Msg.h3_accept] refines
    [H2Msg.accept] ([H3Msg.h3_accept_refines_h2]), and the theorem holds
    for any acceptor, so the HTTP/3 front end is a special case. *)
Theorem trans_agree_h3 d :
  d_front d (XT TBodyFraming) = @Rfc (XT TBodyFraming) BfClFromData -> TransAgreeSim fconn front_h3 ser_of d.
Proof. apply trans_agree_of. Qed.

(** What [TransAgreeSim] keeps exactly: the number of requests, and
    their method, target and content. *)
Corollary trans_agree_h2_exact d w ms :
  d_front d (XT TBodyFraming) = @Rfc (XT TBodyFraming) BfClFromData ->
  front_h2 (d_front d) w = Some ms ->
  let rs := fst (stream (d_back d) (serialize_all ser_of (d_front d) ms)) in
  map req_method rs = map req_method ms /\ map req_target rs = map req_target ms
  /\ map req_body rs = map req_body ms.
Proof.
  intros Hb Hf. pose proof (trans_agree_h2 d Hb w ms Hf) as H. cbv zeta.
  set (rs := fst (stream (d_back d) (serialize_all ser_of (d_front d) ms))) in *.
  clearbody rs. clear Hf.
  induction H as [|r r' ms rs (Hm & Ht & _ & _ & Hbd & _) _ IH]; [repeat split|].
  destruct IH as (A & B & C). simpl. rewrite Hm, Ht, Hbd, A, B, C. repeat split.
Qed.

(** The single-message query at the H3 front end, for completeness. *)
Theorem tagree_h3_on_clean p t b fs data tr q :
  tp_body t = BfClFromData -> H3Msg.h3_accept p fs data tr = Some q -> h1_ok t q = true ->
  agrees1 p t b fs data tr = true.
Proof.
  intros Hb Ha Hok. apply (tagree_on_clean p t b fs data tr q Hb); [|exact Hok].
  exact (H3Msg.h3_accept_refines_h2 p fs data tr q Ha).
Qed.

(** ** Routing: [RouteAgree] *)

Theorem route_agree_of acc mp d :
  d_front d (XT TBodyFraming) = @Rfc (XT TBodyFraming) BfClFromData ->
  RouteAgree fconn (front_of acc mp) ser_of req_target d.
Proof.
  intros Hb. apply trans_agree_sim_gives_route; [|exact (trans_agree_of acc mp d Hb)].
  intros r r' (_ & Ht & _). exact Ht.
Qed.

Theorem route_agree_h2 d :
  d_front d (XT TBodyFraming) = @Rfc (XT TBodyFraming) BfClFromData -> RouteAgree fconn front_h2 ser_of req_target d.
Proof. apply route_agree_of. Qed.

Theorem route_agree_h3 d :
  d_front d (XT TBodyFraming) = @Rfc (XT TBodyFraming) BfClFromData -> RouteAgree fconn front_h3 ser_of req_target d.
Proof. apply route_agree_of. Qed.

(** ** Candidate witness 3, refuted

    [docs/h2-h3-design.md] §7: a front end at [PlFieldValue] accepts
    [:path = "/a /b"]; the translation is [GET /a /b HTTP/1.1]; a back end
    with [lenient_request_line] was expected to route it to [/a].  It does
    not: RFC 9112 §3's whitespace-delimited parsing still needs exactly
    three words, so every profile -- the loosest included -- refuses the
    line, and so do the nginx and HAProxy request-line models.  The
    witness is a 400, not a routing disagreement. *)
Definition fl_sp_path3 : list field :=
  [(pname PkMethod, s_get); (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkPath, [x2f; x61; SP; x2f; x62]); (pname PkAuthority, [x61])].

Definition q_sp_path3 : h2req :=
  mkH2Req s_get [x68; x74; x74; x70] (Some [x61]) [x2f; x61; SP; x2f; x62] [] [] [].

(** The HTTP/2 front end does accept it, at the RFC-internal
    [PlFieldValue]. *)
Example witness3_accepted :
  accept p_loose fl_sp_path3 [] [] = Some q_sp_path3.
Proof. vm_compute. reflexivity. Qed.

Lemma witness3_lenient_rejects :
  spec lenient (serialize t_base q_sp_path3) = OReject 400.
Proof. vm_compute. reflexivity. Qed.

(** Every back-end profile takes no request from it. *)
Theorem witness3_refuted b : fst (stream b (serialize t_base q_sp_path3)) = [].
Proof.
  unfold stream. cbn [stream_fuel].
  destruct (spec b (serialize t_base q_sp_path3)) as [r rest c| |] eqn:E; [|reflexivity|reflexivity].
  exfalso. apply spec_accept in E.
  apply (Req_mono b lenient (profile_le_lenient b)) in E.
  destruct (spec_complete lenient _ _ _ _ E) as (r' & c' & E' & _).
  rewrite witness3_lenient_rejects in E'. discriminate.
Qed.

Example witness3_ngx_rejects lim :
  NgxReq.ngx_req lim (serialize t_base q_sp_path3) = NgxReq.NErr.
Proof. reflexivity. Qed.

Example witness3_hap_rejects :
  HapReq.hap_req (serialize t_base q_sp_path3) = HapReq.RErr.
Proof. vm_compute. reflexivity. Qed.

(** The checked translator refuses it before writing. *)
Example witness3_not_clean : h1_ok t_base q_sp_path3 = false.
Proof. vm_compute. reflexivity. Qed.

(** And no HTTP/3-conforming front end accepts it: RFC 9114 §4.1.2 makes
    an invalid [:path] malformed, which only [PlSyntax] enforces
    ([Downgrade.h3_pseudo_rfc]). *)
Theorem witness3_not_h3 p :
  h3_pseudo_rfc (mp_pseudo p) = true -> H3Msg.h3_accept p fl_sp_path3 [] [] = None.
Proof.
  destruct p as [n v l h]. cbn [mp_pseudo]. destruct l; try discriminate. intros _.
  destruct n, v, h; vm_compute; reflexivity.
Qed.

(** ** The response direction: HTTP/1.1 upstream -> HTTP/2 or HTTP/3

    RFC 9113 §8.2.2 and RFC 9114 §4.2: a translating intermediary MUST
    remove the connection-specific fields (and the fields the Connection
    field names, RFC 9110 §7.6.1) and lowercase field names (RFC 9113
    §8.2).  The content goes into DATA frames, which delimit it, so the
    HTTP/1.1 framing fields are dropped too: Content-Length is optional
    in HTTP/2 and HTTP/3, and a stale one is the one thing that could make
    the client find the response malformed (RFC 9113 §8.1.1).  A 101
    cannot be translated (RFC 9113 §8.6, RFC 9114 §4.5): there is no
    Upgrade in HTTP/2 or HTTP/3. *)

Definition up_drop (opts : list bytes) (n : bytes) : bool :=
  conn_specific (lower n) || bytes_eqb (lower n) te_name || bytes_eqb (lower n) cl_name
  || existsb (bytes_eqb (lower n)) opts.

Definition up_fields (opts : list bytes) (fs : list field) : list field :=
  map (fun f => (lower (fst f), snd f)) (filter (fun f => negb (up_drop opts (fst f))) fs).

Definition digit_byte (k : nat) : byte :=
  match Byte.of_nat (48 + k) with Some b => b | None => x30 end.

Definition status3 (c : nat) : bytes :=
  [digit_byte (c / 100); digit_byte ((c / 10) mod 10); digit_byte (c mod 10)].

Definition up_translate (r : Response.response) : option (list field * list bytes * list field) :=
  if Nat.eqb (Response.rsp_status r) 101 then None
  else
    let opts := conn_options (Response.rsp_fields r) in
    Some ((status_name, status3 (Response.rsp_status r)) :: up_fields opts (Response.rsp_fields r),
          [Response.rsp_body r],
          up_fields opts (Response.rsp_trailers r)).

Lemma digit_byte_ok k : k < 10 -> is_digit (digit_byte k) = true /\ bnat (digit_byte k) - 48 = k.
Proof.
  intros H. do 10 (destruct k as [|k]; [split; reflexivity|]). lia.
Qed.

Theorem status3_code c :
  100 <= c <= 999 -> status_code (status3 c) = Some c.
Proof.
  intros Hc. unfold status_code, status3, decimal.
  destruct (digit_byte_ok (c / 100)) as [D1 V1]; [apply Nat.Div0.div_lt_upper_bound; lia|].
  destruct (digit_byte_ok ((c / 10) mod 10)) as [D2 V2]; [apply Nat.mod_upper_bound; lia|].
  destruct (digit_byte_ok (c mod 10)) as [D3 V3]; [apply Nat.mod_upper_bound; lia|].
  cbn [fold_left]. rewrite D1, D2, D3, V1, V2, V3. f_equal.
  assert (E1 : c / 100 = (c / 10) / 10) by (rewrite Nat.Div0.div_div; reflexivity).
  rewrite E1. pose proof (Nat.div_mod_eq (c / 10) 10). pose proof (Nat.div_mod_eq c 10). lia.
Qed.

Lemma up_fields_no_cl opts fs :
  filter (fun f => bytes_eqb (fst f) cl_name) (up_fields opts fs) = [].
Proof.
  unfold up_fields. induction fs as [|[n v] fs IH]; [reflexivity|].
  cbn [filter]. unfold up_drop at 1. cbn [fst].
  destruct (bytes_eqb (lower n) cl_name) eqn:E.
  - rewrite !orb_true_r, orb_true_l. exact IH.
  - destruct (negb (conn_specific (lower n) || bytes_eqb (lower n) te_name || false
                   || existsb (bytes_eqb (lower n)) opts)); [|exact IH].
    cbn [map filter fst]. rewrite E. exact IH.
Qed.

Lemma field_checks_no_pseudo p fs :
  field_checks p fs = true -> existsb (fun f => is_pseudo (fst f)) fs = false.
Proof.
  unfold field_checks. induction fs as [|[n v] fs IH]; [reflexivity|].
  cbn [forallb existsb fst snd]. rewrite !andb_true_iff. intros [[[Hn _] _] Hfs].
  rewrite (IH Hfs), orb_false_r.
  destruct n as [|c n]; [reflexivity|]. unfold name_ok in Hn. apply andb_true_iff in Hn as [_ Hn].
  unfold is_pseudo. destruct (mp_name p); cbn [forallb] in Hn; apply andb_true_iff in Hn as [Hc _].
  - unfold name_byte_min in Hc. destruct (byte_eqb c COLON); [|reflexivity].
    rewrite andb_false_r, andb_false_l in Hc. discriminate.
  - unfold name_byte_full in Hc. destruct (byte_eqb c COLON) eqn:Ec; [|reflexivity].
    apply byte_eqb_eq in Ec. subst c. vm_compute in Hc. discriminate.
Qed.

Lemma split_status_regular fs :
  existsb (fun f => is_pseudo (fst f)) fs = false ->
  forall seen st, split_status seen st fs = Some (st, fs).
Proof.
  induction fs as [|[n v] fs IH]; intros H seen st; [reflexivity|].
  cbn [existsb fst] in H. apply orb_false_iff in H as [Hn Hfs].
  cbn [split_status]. rewrite Hn, (IH Hfs). reflexivity.
Qed.

Lemma split_status_head v hf :
  existsb (fun f => is_pseudo (fst f)) hf = false ->
  split_status false None ((status_name, v) :: hf) = Some (Some v, hf).
Proof. intros H. simpl. apply split_status_regular. exact H. Qed.

(** The client side accepts the translation, with the status and the
    content unchanged.  The condition is the client's own field check
    on the translated fields (computable); the connection-specific and
    framing parts of [H2Msg.field_checks] hold by construction
    ([up_fields_allowed]). *)
Theorem up_translate_accepted p m r fs data tr :
  up_translate r = Some (fs, data, tr) ->
  100 <= Response.rsp_status r <= 999 ->
  field_checks p (tl fs) = true -> field_checks p tr = true ->
  resp_content_ok m (Response.rsp_status r) [Response.rsp_body r] = true ->
  accept_resp p m fs data tr
  = Some (mkH2Resp (status3 (Response.rsp_status r)) (tl fs) (Response.rsp_body r) tr).
Proof.
  unfold up_translate. destruct (Response.rsp_status r =? 101); [discriminate|].
  intros E Hst Hf Ht Hc. injection E as <- <- <-. cbn [tl] in Hf |- *.
  set (opts := conn_options (Response.rsp_fields r)) in *.
  set (hf := up_fields opts (Response.rsp_fields r)) in *.
  set (tf := up_fields opts (Response.rsp_trailers r)) in *.
  unfold accept_resp, project_resp.
  rewrite (field_checks_no_pseudo p tf Ht).
  rewrite (split_status_head _ hf (field_checks_no_pseudo p hf Hf)).
  rewrite (status3_code _ Hst). cbn [p_fields p_trailers concat]. rewrite app_nil_r.
  rewrite Hf, Ht, Hc, andb_true_r. unfold cl_consistent_resp, cl_consistent.
  subst hf. rewrite up_fields_no_cl. destruct (no_content m (Response.rsp_status r)); reflexivity.
Qed.

(** The connection-specific fields are gone whatever the upstream sent,
    so [H2Msg.field_allowed] never fails on a translation. *)
Theorem up_fields_allowed opts fs f :
  In f (up_fields opts fs) -> field_allowed f = true.
Proof.
  unfold up_fields. intros H. apply in_map_iff in H as ([n v] & <- & H).
  apply filter_In in H as [_ H]. cbn [fst] in H |- *. unfold up_drop in H.
  apply negb_true_iff in H. rewrite !orb_false_iff in H. destruct H as [[[Hc Ht] _] _].
  unfold field_allowed. cbn [fst snd]. rewrite Hc, Ht. reflexivity.
Qed.

(** A 101 is never translated. *)
Theorem up_translate_no_101 r : Response.rsp_status r = 101 -> up_translate r = None.
Proof. intros H. unfold up_translate. rewrite H. reflexivity. Qed.

(** A computed case: [HTTP/1.1 200 OK] with a stale [Content-Length: 9],
    [Connection: keep-alive, x-hop], an [X-Hop] field and a [Server]
    field, carrying five bytes.  The client accepts the translation with
    status 200, the content intact, and only [server] left. *)
Definition ex_up_resp : Response.response :=
  Response.mkResponse (1, 1) 200 [x4f; x4b]
    [(s_cl, [x39]);
     ([x43; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e],
      [x6b; x65; x65; x70; x2d; x61; x6c; x69; x76; x65; x2c; SP; x78; x2d; x68; x6f; x70]);
     ([x58; x2d; x48; x6f; x70], [x31]);
     ([x53; x65; x72; x76; x65; x72], [x61])]
    [x41; x42; x43; x44; x45] [].

Example ex_up_translate :
  match up_translate ex_up_resp with
  | Some (fs, data, tr) => accept_resp p_strict [x47; x45; x54] fs data tr
  | None => None
  end = Some (mkH2Resp [x32; x30; x30] [([x73; x65; x72; x76; x65; x72], [x61])]
                       [x41; x42; x43; x44; x45] []).
Proof. vm_compute. reflexivity. Qed.
