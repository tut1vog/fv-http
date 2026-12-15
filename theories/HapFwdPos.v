(** * HAProxy 3.5.0: where the regenerated framing field is written

    [Pair.hap_fwd_req] writes the Content-Length or Transfer-Encoding that
    HAProxy regenerates at the end of the field section.  HAProxy writes
    it where the HTX block of the original framing field was:
    [h1_make_headers] (src/mux_h1.c, v3.5.0) walks the HTX header blocks
    in order and, on the "content-length" or "transfer-encoding" block,
    writes the regenerated value in its place ([h1_process_output_conn_mode]
    and the [H1_MF_XFER_LEN] branches); the other framing blocks are
    skipped.  Only a request that arrived with neither field gets the
    "content-length: 0" of [H1S_F_BODYLESS_REQ] at the end
    ([h1_make_eoh]).

    [hap_place g fs] is that: the client's fields with the hidden names
    dropped, and [g] at the place of the first framing field, or at the
    end when there is none.  [hap_fwd_req_pos] is the forwarding model
    with it.

    - [hap_place_values]: no name's value list changes, compared with
      the end-of-section placement of [Pair.hap_fwd_req];
    - [hap_fwd_pos_is_qser]: the positioned write is a [ReqFwd.qser]
      write, under the same side condition [Pair.hap_fwd_ok];
    - [pair_hapx_*]: the pair theorems for HAProxy in front, with the
      field at its real place, behind nginx, HAProxy, Pingora, Node.js
      and any RFC receiver.

    The approximation that remains in the request writer is the "te:
    trailers" that HAProxy may keep (dropped here); "te" is not a framing
    field and its value has no bearing on [qser_ok]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec H1Ser FwdSer ReqFwd.
From FvHttp Require Pair PingoraFwd HapReq.
Import ListNotations.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Abbreviation drop_names := Pair.drop_names.
Local Abbreviation hidden := Pair.hap_req_hidden.

Definition is_framing (f : field) : bool :=
  bytes_eqb (lower (fst f)) s_content_length || bytes_eqb (lower (fst f)) s_transfer_encoding.

Definition is_hidden (f : field) : bool := existsb (bytes_eqb (lower (fst f))) hidden.

Fixpoint hap_place (g : field) (fs : list field) : list field :=
  match fs with
  | [] => [g]
  | f :: fs' =>
      if is_framing f then g :: drop_names hidden fs'
      else if is_hidden f then hap_place g fs'
      else f :: hap_place g fs'
  end.

Definition hap_fwd_req_pos (part : bytes -> list bytes) (m u : bytes) (fs : list field)
  (chunked : bool) (body : bytes) (tr : list field) : qwrite :=
  if chunked then
    mkQw hex m u (hap_place Pair.te_hdr fs) (QChunk (part body) tr) body
  else
    mkQw hex m u (hap_place (Pair.cl_hdr (length body)) fs) QLen body.

(** ** The placement keeps every value list *)

Lemma framing_hidden f : is_framing f = true -> is_hidden f = true.
Proof.
  unfold is_framing, is_hidden. intros H. apply orb_true_iff in H as [H|H];
  apply bytes_eqb_eq in H; rewrite H; reflexivity.
Qed.

Lemma drop_cons_hidden f fs : is_hidden f = true -> drop_names hidden (f :: fs) = drop_names hidden fs.
Proof. intros H. unfold Pair.drop_names, is_hidden in *. cbn [filter]. rewrite H. reflexivity. Qed.

Lemma drop_cons_kept f fs : is_hidden f = false -> drop_names hidden (f :: fs) = f :: drop_names hidden fs.
Proof. intros H. unfold Pair.drop_names, is_hidden in *. cbn [filter]. rewrite H. reflexivity. Qed.

Theorem hap_place_values nm g fs :
  exists a b, field_values nm (drop_names hidden fs) = a ++ b /\
              field_values nm (hap_place g fs) = a ++ field_values nm [g] ++ b.
Proof.
  induction fs as [|f fs IH].
  - exists [], []. split; [reflexivity|]. cbn [hap_place app]. rewrite app_nil_r. reflexivity.
  - cbn [hap_place].
    destruct (is_framing f) eqn:Ef.
    + rewrite (drop_cons_hidden f fs (framing_hidden f Ef)).
      exists [], (field_values nm (drop_names hidden fs)). split; [reflexivity|].
      change (g :: drop_names hidden fs) with ([g] ++ drop_names hidden fs). apply PingoraFwd.fv_app.
    + destruct (is_hidden f) eqn:Eh.
      * rewrite (drop_cons_hidden f fs Eh). exact IH.
      * rewrite (drop_cons_kept f fs Eh). destruct IH as (a & b & E1 & E2).
        exists (field_values nm [f] ++ a), b.
        change (f :: drop_names hidden fs) with ([f] ++ drop_names hidden fs).
        change (f :: hap_place g fs) with ([f] ++ hap_place g fs).
        rewrite !PingoraFwd.fv_app, E1, E2. rewrite <- !app_assoc. auto.
Qed.

(** For a name the placed field does not carry, nothing changes; for its
    own name, the dropped list carries none, so the value list is [g]'s. *)
Lemma hap_place_other nm g fs : field_values nm [g] = [] ->
  field_values nm (hap_place g fs) = field_values nm (drop_names hidden fs).
Proof.
  intros Hg. destruct (hap_place_values nm g fs) as (a & b & E1 & E2).
  rewrite E2, E1, Hg. reflexivity.
Qed.

Lemma hap_place_own nm g fs : field_values nm (drop_names hidden fs) = [] ->
  field_values nm (hap_place g fs) = field_values nm [g].
Proof.
  intros Hd. destruct (hap_place_values nm g fs) as (a & b & E1 & E2).
  rewrite Hd in E1. symmetry in E1. apply app_eq_nil in E1 as [-> ->].
  rewrite E2, app_nil_r. reflexivity.
Qed.

Lemma hap_place_ok g fs :
  forallb field_ok (hap_place g fs) = forallb field_ok (drop_names hidden fs) && field_ok g.
Proof.
  induction fs as [|f fs IH]; cbn [hap_place].
  - cbn. rewrite andb_true_r. reflexivity.
  - destruct (is_framing f) eqn:Ef.
    + rewrite (drop_cons_hidden f fs (framing_hidden f Ef)). cbn [forallb]. apply andb_comm.
    + destruct (is_hidden f) eqn:Eh.
      * rewrite (drop_cons_hidden f fs Eh). exact IH.
      * rewrite (drop_cons_kept f fs Eh). cbn [forallb]. rewrite IH. apply andb_assoc.
Qed.

(** ** The positioned write is a [qser] *)

Theorem hap_fwd_pos_is_qser part m u fs chunked body tr :
  Pair.hap_fwd_ok m u fs chunked tr = true ->
  (chunked = true -> concat (part body) = body) ->
  qw_ok (hap_fwd_req_pos part m u fs chunked body tr) /\
  qw_m (hap_fwd_req_pos part m u fs chunked body tr) = m /\
  qw_t (hap_fwd_req_pos part m u fs chunked body tr) = u /\
  qw_body (hap_fwd_req_pos part m u fs chunked body tr) = body.
Proof.
  unfold Pair.hap_fwd_ok. intros H Hpart. rewrite !andb_true_iff in H.
  destruct H as [[[[[[Hm Hu] Htg] Hcn] Hfs] Hho] Htr].
  set (ds := drop_names hidden fs) in *.
  assert (Hnc : field_values s_content_length ds = []) by apply (Pair.drop_names_values _ _ _ Pair.hap_hidden_cl).
  assert (Hnt : field_values s_transfer_encoding ds = []) by apply (Pair.drop_names_values _ _ _ Pair.hap_hidden_te).
  assert (Hhost : forall g, field_values s_host [g] = [] ->
            host_ok 1 (hap_place g fs) = host_ok 1 ds).
  { intros g Hg. unfold host_ok. rewrite (hap_place_other _ _ _ Hg). reflexivity. }
  unfold hap_fwd_req_pos.
  destruct chunked; cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  - split; [|auto]. cbn [orb] in Htr.
    unfold qw_ok. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
    split; [apply hex_hx_ok|]. split.
    + unfold qser_ok. rewrite Hm, Hu, Htg, Hcn, hap_place_ok. fold ds. rewrite Hfs.
      rewrite (Hhost Pair.te_hdr eq_refl). fold ds. rewrite Hho. reflexivity.
    + cbn [qfr_ok]. split; [|split; [|split]].
      * rewrite (hap_place_own _ _ _ Hnt). reflexivity.
      * rewrite (hap_place_other s_content_length Pair.te_hdr fs eq_refl). exact Hnc.
      * exact (Hpart eq_refl).
      * exact Htr.
  - split; [|auto].
    unfold qw_ok. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
    split; [apply hex_hx_ok|]. split.
    + unfold qser_ok. rewrite Hm, Hu, Htg, Hcn, hap_place_ok. fold ds. rewrite Hfs, Pair.cl_hdr_ok.
      rewrite (Hhost (Pair.cl_hdr (length body)) eq_refl). fold ds. rewrite Hho. reflexivity.
    + cbn [qfr_ok]. split.
      * rewrite (hap_place_other s_transfer_encoding (Pair.cl_hdr (length body)) fs eq_refl). exact Hnt.
      * unfold cl_ok. rewrite (hap_place_own _ _ _ Hnc).
        change (field_values s_content_length [Pair.cl_hdr (length body)]) with [snd (Pair.cl_hdr (length body))].
        rewrite Pair.cl_hdr_snd.
        destruct (dec_ok (length body)) as [Hd Hv]. apply matchb_spec in Hd.
        rewrite Hd, Hv, Nat.eqb_refl. reflexivity.
Qed.

(** The two placements write the same request up to the order of fields
    with different names. *)
Theorem hap_pos_same_values part m u fs chunked body tr nm :
  field_values nm (qw_fs (hap_fwd_req_pos part m u fs chunked body tr)) =
  field_values nm (qw_fs (Pair.hap_fwd_req part m u fs chunked body tr)) \/
  field_values nm (drop_names hidden fs) <> [].
Proof.
  unfold hap_fwd_req_pos, Pair.hap_fwd_req.
  destruct (field_values nm (drop_names hidden fs)) eqn:Ed; [left|right; discriminate].
  destruct chunked; cbn [qw_fs]; rewrite PingoraFwd.fv_app, Ed, (hap_place_own _ _ _ Ed); reflexivity.
Qed.

(** ** Pair theorems, HAProxy in front with the field in place *)

Definition hapx_front (w : qwrite) : Prop :=
  exists part m u fs chunked body tr,
    w = hap_fwd_req_pos part m u fs chunked body tr /\
    Pair.hap_fwd_ok m u fs chunked tr = true /\
    (chunked = true -> concat (part body) = body).

Lemma hapx_front_ok w : hapx_front w -> qw_ok w.
Proof.
  intros (part & m & u & fs & chunked & body & tr & -> & Hok & Hp).
  exact (proj1 (hap_fwd_pos_is_qser part m u fs chunked body tr Hok Hp)).
Qed.

Ltac pair_tac F := intros H; apply be_stream_prefix; [apply F|];
  eapply Forall_impl; [|exact H]; exact hapx_front_ok.

Theorem pair_hapx_ngx lim fuel ws : Forall hapx_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac faithful_ngx. Qed.

Theorem pair_hapx_hap fuel ws : Forall hapx_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac faithful_hap. Qed.

Theorem pair_hapx_rfc q fuel ws : Forall hapx_front ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac faithful_spec. Qed.

Theorem pair_hapx_pg fuel ws : Forall hapx_front ws ->
  exists k, k <= length ws /\ be_stream PingoraFwd.be_pg fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac PingoraFwd.faithful_pg. Qed.

Theorem pair_hapx_node fuel ws : Forall hapx_front ws ->
  exists k, k <= length ws /\ be_stream PingoraFwd.be_node fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac PingoraFwd.faithful_node. Qed.

(** ** Computed: the field lands where the client put it *)

Definition w_mid : bytes :=
  HapReq.req_of ["POST /a HTTP/1.1"; "Host: a"; "Content-Length: 3"; "X-B: v"] (Pair.s2b "abc").

Example hap_place_mid :
  match HapReq.hap_req w_mid with
  | HapReq.RAccept m u _ fs b tr _ _ =>
      qw_fs (hap_fwd_req_pos PingoraFwd.one_chunk m u fs false b tr) =
        [(Pair.s2b "Host", Pair.s2b "a"); Pair.cl_hdr 3; (Pair.s2b "X-B", Pair.s2b "v")] /\
      qw_fs (Pair.hap_fwd_req PingoraFwd.one_chunk m u fs false b tr) =
        [(Pair.s2b "Host", Pair.s2b "a"); (Pair.s2b "X-B", Pair.s2b "v"); Pair.cl_hdr 3]
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.
