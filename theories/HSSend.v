(** * HS13-HS19 (file HSSend): H1-v2, a request sender relation taken from the RFC 9112 grammar

    H1-v1 ([HSDomain]) writes one canonical layout: "name:value" with no
    optional whitespace, chunk sizes from one function, no chunk
    extensions, last chunk "0", and only [Transfer-Encoding: chunked].
    This file replaces it by the sender relation [RfcSends] read off
    RFC 9112 and RFC 9110 directly (docs/hs-ii-a-v1.md, HS11-HS13):

    - field lines [field-name ":" OWS field-value OWS] (RFC 9112 §5.1):
      [xfield_ok (n, v)] says the raw text [v] after the colon matches
      [Grammar.field_line_rest], which is [OWS *field-content OWS]; the
      field the line carries is [(n, trim v)] ([trimf]).  The same holds
      for trailer lines (RFC 9112 §7.1.2);
    - chunks [chunk-size [chunk-ext] CRLF chunk-data CRLF] with any size
      spelling of the right value and any [chunk_ext], and a last chunk
      [1*("0") [chunk-ext] CRLF] (RFC 9112 §7.1, [chunk3], [xchunks]);
    - Transfer-Encoding any list of [transfer_coding] elements whose last
      coding is chunked, with parameters, and no Content-Length (RFC 9112
      §6.1, §6.2, [te_frames]); chunked at most once ([te_once], a MUST
      kept in the relation, used by no proof);
    - otherwise the H1-v1 rules on the carried fields: request-line in
      the grammar, HTTP/1.1, [target_ok strict] (no userinfo, asterisk
      only with OPTIONS), exactly one valid Host, Content-Length a single
      [1*DIGIT] equal to the content length or absent with no content, no
      CONNECT.

    Results:
    - [rfc_sends_roundtrip]: one RFC profile, [p_tc] ([strict] that
      accepts codings before chunked and transfer-coding parameters),
      reads every write back and stops at its end;
    - [selfdelim_of_req]: a read-back by one profile gives
      [HSMain.SelfDelim] (by [Ambiguity.req_unique]); [rfc_sends_selfdelim]
      (HS18), [rfc_sends_nonempty] (HS15), [hs_h1v2_no] (HS19): NO on
      H1-v2;
    - [rfc_sends_allowed], [rfc_sends_accept_unique] (HS16): [Allowed]
      accepts every H1-v2 write, and each of its accepts reads the written
      request and stops at the end; [xw_ext_strict_rejects]: the strict
      profile refuses some H1-v2 writes (501), which takes no request;
    - [of_qw_bytes], [of_xw_sends], [of_qw_sends] (HS14): H1-v1, and the
      intermediate OWS layer [xw_ok], sit inside H1-v2 with the same
      bytes; [h1v2_strictly_larger] (structured domains) and
      [h1v2_bytes_strictly_larger] (byte languages): H1-v2 is strictly
      larger; [hs_h1v2c_nonvacuous] (no content coding involved) and
      [hs_h1v2x_nonvacuous] (framing-layer witness with gzip): the domain
      is not empty.

    The intermediate layer [xw_ok] (OWS around field values over
    [ReqFwd.qwrite]) is the first step of the handoff and is kept: it
    shows OWS alone is covered with the reader being [strict]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore HSDomain HSMain.
Import ListNotations.

(** ** The field lines *)

Definition xfield_ok (f : field) : bool := matchb field_name (fst f) && matchb field_line_rest (snd f).

Definition trimf (f : field) : field := (fst f, trim (snd f)).

Lemma field_ok_xfield f : field_ok f = true -> xfield_ok f = true /\ trimf f = f.
Proof.
  destruct f as [n v]. unfold field_ok, xfield_ok, trimf. cbn. rewrite !andb_true_iff.
  intros [[Hn Hv] Ht]. apply bytes_eqb_eq in Ht. rewrite Hn, Hv, Ht. auto.
Qed.

Lemma flush_strict_raw n v : xfield_ok (n, v) = true ->
  flush strict PFields (Some (n, v)) = Some [(n, trim v)].
Proof.
  unfold xfield_ok. cbn. intros H. apply andb_true_iff in H as [_ Hv].
  unfold flush, fvalue, frule. cbn. rewrite Hv. reflexivity.
Qed.

Lemma xser_fields_ok fs : forall cur o first z,
  flush strict PFields cur = Some o -> forallb xfield_ok fs = true ->
  Fields strict PFields cur first (flat_map ser_field fs ++ CRLF_b ++ z) (o ++ map trimf fs) z.
Proof.
  induction fs as [|[n v] fs IH]; intros cur o first z Hf Hok.
  - simpl. rewrite app_nil_r. eapply F_end; [|exact Hf].
    exact (pline_strict PFields [] z (Forall_nil _)).
  - simpl in Hok |- *. apply andb_true_iff in Hok as [Hn Hfs].
    pose proof Hn as Hn'. unfold xfield_ok in Hn'. simpl in Hn'.
    apply andb_true_iff in Hn' as [Hname Hval].
    apply matchb_spec in Hname, Hval.
    replace ((ser_field (n, v) ++ flat_map ser_field fs) ++ CR :: LF :: z)
      with ((n ++ COLON :: v) ++ CR :: LF :: (flat_map ser_field fs ++ CR :: LF :: z))
      by (unfold ser_field, CRLF_b; cbn [fst snd]; rewrite <- !app_assoc; cbn [app];
          rewrite <- !app_assoc; reflexivity).
    change (o ++ trimf (n, v) :: map trimf fs) with (o ++ ([(n, trim v)] ++ map trimf fs)).
    eapply F_field.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_name Hname)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_flr Hval)].
    + exact Hname.
    + exact Hf.
    + exact (IH _ _ false z (flush_strict_raw n v Hn) Hfs).
Qed.

Lemma ltrim_in b u : In b (ltrim u) -> In b u.
Proof. induction u as [|c u IH]; cbn; [auto|]. destruct (is_sp_htab c); [intros H; right; auto|auto]. Qed.

Lemma trim_in b u : In b (trim u) -> In b u.
Proof.
  unfold trim, rtrim. intros H. apply in_rev in H. apply ltrim_in in H. apply in_rev in H. apply ltrim_in. exact H.
Qed.

Lemma conn_noctl_trim fs : forallb xfield_ok fs = true -> conn_noctl (map trimf fs) = true.
Proof.
  intros Hfs. unfold conn_noctl, field_values. apply forallb_forall. intros v Hv.
  apply in_map_iff in Hv as (f & <- & Hf). apply filter_In in Hf as [Hf _].
  apply in_map_iff in Hf as ([n u] & <- & Hu). cbn [trimf snd].
  eapply forallb_forall in Hfs; [|exact Hu]. unfold xfield_ok in Hfs. cbn [fst snd] in Hfs.
  apply andb_true_iff in Hfs as [_ Hv]. apply matchb_spec in Hv.
  pose proof (alpha_ok_sound _ _ _ noctl_flr Hv) as A. rewrite Forall_forall in A.
  apply forallb_forall. intros b Hb. exact (A b (trim_in b u Hb)).
Qed.

(** ** The writes *)

Definition xser_ok (m t : bytes) (fs : list field) : bool :=
  matchb method_r m && matchb request_target t && target_ok strict m t &&
  forallb xfield_ok fs && host_ok 1 (map trimf fs) && negb (bytes_eqb m s_CONNECT).

Definition xw_ok (w : qwrite) : Prop :=
  hx_ok (qw_hx w) /\ xser_ok (qw_m w) (qw_t w) (qw_fs w) = true /\
  qfr_ok (map trimf (qw_fs w)) (qw_fr w) (qw_body w).

Definition xw_req (w : qwrite) : request :=
  mkRequest (qw_m w) (qw_t w) (1, 1) (map trimf (qw_fs w)) (qw_body w) (qtr (qw_fr w)).

Lemma te_chunked_elems' : list_elems [s_chunked] = [s_chunked].
Proof. vm_compute. reflexivity. Qed.

Theorem xw_roundtrip w y : xw_ok w ->
  Req strict (qw_bytes w ++ y) (xw_req w) y (negb (persistent 1 (map trimf (qw_fs w)))).
Proof.
  destruct w as [hx m t fs fr body]. unfold xw_ok, qw_bytes, xw_req. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  intros (Hx & Hok & Hfr). unfold xser_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] Htg] Hfs] Hho] Hcn].
  apply matchb_spec in Hm, Ht.
  set (gs := map trimf fs) in *.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  assert (Hb : Body strict 1 gs (qpayload hx fr body ++ y) body (qtr fr) y false).
  { destruct fr as [|cs tr]; cbn [qpayload qtr] in *.
    - destruct Hfr as [Hte Hcl]. unfold cl_ok in Hcl.
      destruct (field_values s_content_length gs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
      + apply is_nil_true in Hcl. subst body. cbn [app]. apply B_none; assumption.
      + apply andb_true_iff in Hcl as [Hc Hn]. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn.
        eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
        * discriminate.
        * constructor; [exact Hc|constructor].
        * constructor; [exact Hn|constructor].
        * simpl. lia.
    - destruct Hfr as (Hte & Hcl & Hcs & Htr). subst body.
      replace false with (negb (is_nil_list (field_values s_content_length gs)) || (1 =? 0))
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
      + apply chunk_roundtrip; assumption. }
  assert (E : qser hx m t fs fr body ++ y =
              (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF ::
              (flat_map ser_field fs ++ CRLF_b ++ qpayload hx fr body ++ y)).
  { unfold qser. repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply R_intro.
  - eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict m t s_HTTP11 Hm Ht Hv).
    + exact (xser_fields_ok fs None [] true (qpayload hx fr body ++ y) eq_refl Hfs).
  - reflexivity.
  - exact Htg.
  - exact Hho.
  - exact (conn_noctl_trim fs Hfs).
  - unfold ReqBody. apply negb_true_iff in Hcn. rewrite Hcn. exact Hb.
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 gs); [reflexivity|discriminate Hc].
Qed.

(** ** [SelfDelim] from a read-back by one RFC profile *)

Theorem selfdelim_of_req W (wb : W -> bytes) (P : W -> Prop) :
  (forall w y, P w -> exists p r c, Req p (wb w ++ y) r y c) -> SelfDelim W wb P.
Proof.
  intros H w y q r c Hw HA. apply allowed_accept_iff in HA as (p & _ & _ & Hp).
  destruct (H w y Hw) as (p' & r' & c' & Hp').
  exact (proj2 (req_unique p p' _ _ _ _ _ _ _ Hp Hp')).
Qed.

Theorem xw_selfdelim : SelfDelim qwrite qw_bytes xw_ok.
Proof. apply selfdelim_of_req. intros w y Hw. exists strict, (xw_req w), (negb (persistent 1 (map trimf (qw_fs w)))). exact (xw_roundtrip w y Hw). Qed.

Theorem xw_nonempty : NonEmptyW qwrite qw_bytes xw_ok.
Proof. intros w _. apply qw_bytes_nonempty. Qed.

Theorem hs_h1ows_no : HSNo (GCompliant xw_ok) gx_n (gobs qw_bytes).
Proof. exact (hs_h1_reduction _ _ _ xw_selfdelim xw_nonempty). Qed.

(** ** H1-v1 inside H1-v2 *)

Lemma map_trimf_id fs : forallb field_ok fs = true -> map trimf fs = fs.
Proof.
  induction fs as [|f fs IH]; cbn; [reflexivity|]. intros H. apply andb_true_iff in H as [Hf Hfs].
  rewrite (proj2 (field_ok_xfield f Hf)), IH by exact Hfs. reflexivity.
Qed.

Lemma forallb_field_xfield fs : forallb field_ok fs = true -> forallb xfield_ok fs = true.
Proof.
  induction fs as [|f fs IH]; cbn; [reflexivity|]. intros H. apply andb_true_iff in H as [Hf Hfs].
  rewrite (proj1 (field_ok_xfield f Hf)), IH by exact Hfs. reflexivity.
Qed.

Theorem qw_xw w : qw_ok w -> xw_ok w /\ xw_req w = qw_req w.
Proof.
  intros (Hx & Hok & Hfr). unfold qser_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] Htg] Hfs] Hho] Hcn].
  pose proof (map_trimf_id _ Hfs) as Ei.
  split.
  - split; [exact Hx|]. split.
    + unfold xser_ok. rewrite Hm, Ht, Htg, (forallb_field_xfield _ Hfs), Ei, Hho, Hcn. reflexivity.
    + rewrite Ei. exact Hfr.
  - unfold xw_req, qw_req. rewrite Ei. reflexivity.
Qed.

Theorem h1v1_in_h1v2 : forall w, qw_ok w -> xw_ok w.
Proof. intros w H. exact (proj1 (qw_xw w H)). Qed.

(** "GET / HTTP/1.1", "Host:  a " with OWS on both sides of the value. *)
Definition w_ows : qwrite := mkQw hex [x47; x45; x54] [x2f] [(s_Host, [x20; x09; x61; x20])] QLen [].

Lemma xw_ows_ok : xw_ok w_ows.
Proof.
  split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. cbn. split; vm_compute; reflexivity.
Qed.

Theorem h1v2_strict : xw_ok w_ows /\ ~ qw_ok w_ows.
Proof.
  split; [exact xw_ows_ok|]. intros (_ & Hok & _). vm_compute in Hok. discriminate Hok.
Qed.

(** The H1-v2 domain is not empty, and it contains executions outside H1-v1. *)
Definition t_v2 : gexec qwrite := GX 0 (fun _ => [w_ows; w_post]) (fun _ => be_spec strict) (fun _ => 3).

Theorem hs_h1v2_nonvacuous :
  GCompliant xw_ok t_v2 /\ length (hr (gobs qw_bytes t_v2 0)) = 2 /\ ~ ChainSmuggling (gobs qw_bytes t_v2) 0.
Proof.
  assert (C : GCompliant xw_ok t_v2).
  { intros k _. split.
    - constructor; [exact xw_ows_ok|constructor; [exact (h1v1_in_h1v2 _ w_post_ok)|constructor]].
    - exact (spec_reader_compliant strict eq_refl). }
  split; [exact C|]. split; [vm_compute; reflexivity|exact (hs_h1ows_no _ C)].
Qed.

(** ** Chunk extensions and trailer lines with OWS *)

Lemma lff_chunk_ext : alpha_ok lff chunk_ext = true. Proof. vm_compute. reflexivity. Qed.

Definition ext_ok (e : bytes) : bool := matchb chunk_ext e.

Lemma flush_strict_raw_tr n v : xfield_ok (n, v) = true ->
  flush strict PTrailer (Some (n, v)) = Some [(n, trim v)].
Proof.
  unfold xfield_ok. cbn. intros H. apply andb_true_iff in H as [_ Hv].
  unfold flush, fvalue, frule. cbn. rewrite Hv. reflexivity.
Qed.

Lemma xser_trailer_ok fs : forall cur o first z,
  flush strict PTrailer cur = Some o -> forallb xfield_ok fs = true ->
  Fields strict PTrailer cur first (flat_map ser_field fs ++ CRLF_b ++ z) (o ++ map trimf fs) z.
Proof.
  induction fs as [|[n v] fs IH]; intros cur o first z Hf Hok.
  - simpl. rewrite app_nil_r. eapply F_end; [|exact Hf].
    exact (pline_strict PTrailer [] z (Forall_nil _)).
  - simpl in Hok |- *. apply andb_true_iff in Hok as [Hn Hfs].
    pose proof Hn as Hn'. unfold xfield_ok in Hn'. simpl in Hn'.
    apply andb_true_iff in Hn' as [Hname Hval].
    apply matchb_spec in Hname, Hval.
    replace ((ser_field (n, v) ++ flat_map ser_field fs) ++ CR :: LF :: z)
      with ((n ++ COLON :: v) ++ CR :: LF :: (flat_map ser_field fs ++ CR :: LF :: z))
      by (unfold ser_field, CRLF_b; cbn [fst snd]; rewrite <- !app_assoc; cbn [app];
          rewrite <- !app_assoc; reflexivity).
    change (o ++ trimf (n, v) :: map trimf fs) with (o ++ ([(n, trim v)] ++ map trimf fs)).
    eapply F_field.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_name Hname)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_flr Hval)].
    + exact Hname.
    + exact Hf.
    + exact (IH _ _ false z (flush_strict_raw_tr n v Hn) Hfs).
Qed.


(** ** Chunks as the RFC writes them

    RFC 9112 §7.1:

        chunked-body = *chunk last-chunk trailer-section CRLF
        chunk        = chunk-size [ chunk-ext ] CRLF chunk-data CRLF
        last-chunk   = 1*("0") [ chunk-ext ] CRLF

    A chunk is the triple of its size text, its extension text and its
    data.  The size text is any [chunk_size] whose value is the data
    length (leading zeros included, and a different spelling in every
    chunk); the data is not empty (a zero size is the last chunk).  The
    last chunk is any run of zeros [zs] with an extension [le]. *)
Definition chunk3 := (bytes * bytes * bytes)%type.

Definition c3_data (c : chunk3) : bytes := snd c.

Definition xch_ok (c : chunk3) : bool :=
  match c with
  | (hs, e, d) => matchb chunk_size hs && (hex_value hs =? length d) && negb (is_nil d) && ext_ok e
  end.

Definition xch_bytes (c : chunk3) : bytes :=
  match c with (hs, e, d) => hs ++ e ++ CRLF_b ++ d ++ CRLF_b end.

Definition xchunks (cs : list chunk3) (zs le : bytes) (tr : list field) : bytes :=
  flat_map xch_bytes cs ++ zs ++ le ++ CRLF_b ++ flat_map ser_field tr ++ CRLF_b.

Lemma lff_zeros : alpha_ok lff zeros = true. Proof. vm_compute. reflexivity. Qed.

Theorem xchunks_roundtrip cs zs le tr y :
  forallb xch_ok cs = true -> matchb zeros zs = true -> ext_ok le = true -> forallb xfield_ok tr = true ->
  Chunked strict (xchunks cs zs le tr ++ y) (concat (map c3_data cs)) (map trimf tr) y.
Proof.
  intros Hcs Hz Hle Htr. unfold ext_ok in *. apply matchb_spec in Hle, Hz.
  induction cs as [|[[hs e] d] cs IH].
  - assert (E : xchunks [] zs le tr ++ y = (zs ++ le) ++ CR :: LF :: (flat_map ser_field tr ++ CRLF_b ++ y))
      by (unfold xchunks, CRLF_b; cbn [flat_map]; repeat (cbn [app]; repeat rewrite <- app_assoc); reflexivity).
    rewrite E. cbn [concat map].
    apply (C_last strict _ (flat_map ser_field tr ++ CRLF_b ++ y) zs le).
    + apply line_strict_chunk. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_zeros Hz)|exact (alpha_ok_sound _ _ _ lff_chunk_ext Hle)].
    + exact Hz.
    + exact Hle.
    + change (map trimf tr) with ([] ++ map trimf tr). apply xser_trailer_ok; [reflexivity|exact Htr].
  - cbn [forallb xch_ok] in Hcs. rewrite !andb_true_iff in Hcs.
    destruct Hcs as [[[[Hs Hv] Hne] He] Hcs]. apply matchb_spec in Hs, He. apply Nat.eqb_eq in Hv.
    specialize (IH Hcs). unfold xchunks in IH |- *. cbn [flat_map concat map c3_data snd].
    rewrite <- (app_assoc (xch_bytes (hs, e, d)) (flat_map xch_bytes cs)).
    set (rest := flat_map xch_bytes cs ++ zs ++ le ++ CRLF_b ++ flat_map ser_field tr ++ CRLF_b) in *.
    assert (E : (xch_bytes (hs, e, d) ++ rest) ++ y = (hs ++ e) ++ CR :: LF :: (d ++ CR :: LF :: (rest ++ y))).
    { unfold xch_bytes, CRLF_b. rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc. reflexivity. }
    rewrite E. eapply C_chunk.
    + apply line_strict_chunk. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_chunk_size Hs)|exact (alpha_ok_sound _ _ _ lff_chunk_ext He)].
    + exact Hs.
    + exact He.
    + rewrite Hv. destruct d; [discriminate Hne|cbn; lia].
    + symmetry. exact Hv.
    + reflexivity.
    + exact IH.
Qed.

(** ** Transfer codings

    RFC 9112 §6.1: [Transfer-Encoding = #transfer-coding]; "If any
    transfer coding other than chunked is applied to a request's content,
    the sender MUST apply chunked as the final transfer coding"; "A
    sender MUST NOT apply the chunked transfer coding more than once";
    RFC 9112 §6.2: "A sender MUST NOT send a Content-Length header field
    in any message that contains a Transfer-Encoding header field".

    [te_frames]: the list read from the carried fields is a non-empty list
    of [transfer_coding] elements whose last coding is chunked, and there
    is no Content-Length.  Codings before chunked (gzip, deflate, an
    extension coding) and parameters are allowed; the grammar of
    [transfer_coding] is the RFC's.  [te_once]: the MUST about applying
    chunked once.  It is part of [RfcSends] so that the relation is the
    RFC's, but no proof below uses it. *)
Definition te_elems (gs : list field) : list bytes := list_elems (field_values s_transfer_encoding gs).

Definition te_frames (gs : list field) : Prop :=
  te_elems gs <> [] /\ Forall (matches transfer_coding) (te_elems gs) /\
  last (map coding_name (te_elems gs)) [] = s_chunked /\ field_values s_content_length gs = [].

Definition te_once (gs : list field) : Prop :=
  length (filter (bytes_eqb s_chunked) (map coding_name (te_elems gs))) = 1.

(** The recipient choices of [Spec.Profile] that a write with codings
    before chunked, or with transfer-coding parameters, meets: RFC 9112
    §6.1 (a coding other than chunked: "SHOULD respond with 501" if not
    understood, otherwise framed by chunked), §7 (parameters on chunked
    "SHOULD be treated as an error"), §7.2 (parameters on a compression
    coding, the same).  [p_tc] is [strict] with exactly these three
    choices taken the accepting way.  It is one RFC profile among others;
    nothing below assumes a recipient takes it: [selfdelim_of_req] needs
    only one profile that reads the write back. *)
Definition p_tc : Profile :=
  mkProfile false false false false false false false false false false false true
            false false false false false false false false false true false true.

Lemma strict_le_tc : profile_le strict p_tc.
Proof. apply profile_le_strict. Qed.

(** ** RfcSends: the H1-v2 sender *)

Inductive xfr := XLen | XChunk (cs : list chunk3) (zs le : bytes) (tr : list field).

Record xwrite := mkXw { xw_m : bytes; xw_t : bytes; xw_fs : list field; xw_fr : xfr; xw_body : bytes }.

Definition xpayload (fr : xfr) (body : bytes) : bytes :=
  match fr with XLen => body | XChunk cs zs le tr => xchunks cs zs le tr end.

Definition xtr (fr : xfr) : list field := match fr with XLen => [] | XChunk _ _ _ tr => map trimf tr end.

Definition xw_bytes (w : xwrite) : bytes :=
  xw_m w ++ SP :: xw_t w ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field (xw_fs w) ++ CRLF_b ++
  xpayload (xw_fr w) (xw_body w).

Definition xfr_ok (gs : list field) (fr : xfr) (body : bytes) : Prop :=
  match fr with
  | XLen => field_values s_transfer_encoding gs = [] /\ cl_ok gs body = true
  | XChunk cs zs le tr =>
      te_frames gs /\ te_once gs /\ concat (map c3_data cs) = body /\
      forallb xch_ok cs = true /\ matchb zeros zs = true /\ ext_ok le = true /\ forallb xfield_ok tr = true
  end.

(** HS13: the sender relation of H1-v2. *)
Definition RfcSends (w : xwrite) : Prop :=
  xser_ok (xw_m w) (xw_t w) (xw_fs w) = true /\ xfr_ok (map trimf (xw_fs w)) (xw_fr w) (xw_body w).

Definition rs_req (w : xwrite) : request :=
  mkRequest (xw_m w) (xw_t w) (1, 1) (map trimf (xw_fs w)) (xw_body w) (xtr (xw_fr w)).

Lemma rs_head m t fs z : xser_ok m t fs = true ->
  Head strict ((m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF :: (flat_map ser_field fs ++ CRLF_b ++ z))
       (m, t, (1, 1)) (map trimf fs) z.
Proof.
  intros Hok. unfold xser_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] _] Hfs] _] _]. apply matchb_spec in Hm, Ht.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  eapply H_start.
  - apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
    constructor; [reflexivity|]. apply Forall_app.
    split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
    constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
  - exact (RL_strict strict m t s_HTTP11 Hm Ht Hv).
  - exact (xser_fields_ok fs None [] true z eq_refl Hfs).
Qed.

Lemma te_frames_nonnil gs : te_frames gs -> field_values s_transfer_encoding gs <> [].
Proof. intros (Hne & _) E. apply Hne. unfold te_elems. rewrite E. reflexivity. Qed.

Theorem rfc_sends_roundtrip w y : RfcSends w ->
  Req p_tc (xw_bytes w ++ y) (rs_req w) y (negb (persistent 1 (map trimf (xw_fs w)))).
Proof.
  destruct w as [m t fs fr body]. unfold RfcSends, xw_bytes, rs_req. cbn [xw_m xw_t xw_fs xw_fr xw_body].
  intros (Hok & Hfr). pose proof Hok as Hok'. unfold xser_ok in Hok'. rewrite !andb_true_iff in Hok'.
  destruct Hok' as [[[[[_ _] Htg] Hfs] Hho] Hcn].
  set (gs := map trimf fs) in *.
  assert (Hb : Body p_tc 1 gs (xpayload fr body ++ y) body (xtr fr) y false).
  { destruct fr as [|cs zs le tr]; cbn [xpayload xtr] in *.
    - destruct Hfr as [Hte Hcl]. apply (Body_mono strict p_tc strict_le_tc). unfold cl_ok in Hcl.
      destruct (field_values s_content_length gs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
      + apply is_nil_true in Hcl. subst body. cbn [app]. apply B_none; assumption.
      + apply andb_true_iff in Hcl as [Hc Hn]. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn.
        eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
        * discriminate.
        * constructor; [exact Hc|constructor].
        * constructor; [exact Hn|constructor].
        * simpl. lia.
    - destruct Hfr as (Hte & _ & Hcs & Hch & Hz & Hle & Htr). subst body.
      pose proof (te_frames_nonnil gs Hte) as Hnn.
      destruct Hte as (Hne & Hfa & Hlast & Hcl).
      replace false with (negb (is_nil_list (field_values s_content_length gs)) || (1 =? 0))
        by (rewrite Hcl; reflexivity).
      apply B_chunked.
      + exact Hnn.
      + exact Hne.
      + exact Hfa.
      + exact Hlast.
      + intros HH; exfalso; apply HH; exact Hcl.
      + discriminate.
      + intros _; reflexivity.
      + intros _; reflexivity.
      + intros _; reflexivity.
      + apply (Chunked_mono strict p_tc strict_le_tc). apply xchunks_roundtrip; assumption. }
  assert (E : (m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field fs ++ CRLF_b ++ xpayload fr body) ++ y =
              (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF ::
              (flat_map ser_field fs ++ CRLF_b ++ xpayload fr body ++ y)).
  { repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply R_intro.
  - exact (Head_mono strict p_tc strict_le_tc _ _ _ _ (rs_head m t fs _ Hok)).
  - reflexivity.
  - exact (target_ok_mono strict p_tc strict_le_tc m t Htg).
  - exact Hho.
  - exact (conn_noctl_trim fs Hfs).
  - unfold ReqBody. apply negb_true_iff in Hcn. rewrite Hcn. exact Hb.
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 gs); [reflexivity|discriminate Hc].
Qed.

(** HS16: every H1-v2 write is accepted by [Allowed], and every accept of
    it (by any RFC profile, so by any compliant recipient) reads the
    written request up to SP runs and stops at its end. *)
Theorem rfc_sends_allowed w y : RfcSends w ->
  exists c, Allowed (xw_bytes w ++ y) (OAccept (rs_req w) y c).
Proof.
  intros Hw. eexists. cbn [Allowed].
  exact (Req_mono p_tc lenient_req (profile_le_lenient_req p_tc eq_refl) _ _ _ _ (rfc_sends_roundtrip w y Hw)).
Qed.

Theorem rfc_sends_accept_unique w y q r c : RfcSends w ->
  Allowed (xw_bytes w ++ y) (OAccept q r c) -> req_sim q (rs_req w) /\ r = y.
Proof.
  intros Hw HA. cbn [Allowed] in HA.
  exact (req_unique lenient_req p_tc _ _ _ _ _ _ _ HA (rfc_sends_roundtrip w y Hw)).
Qed.

(** HS18: [SelfDelim] on H1-v2; HS15: nonempty writes; HS19: NO. *)
Theorem rfc_sends_selfdelim : SelfDelim xwrite xw_bytes RfcSends.
Proof.
  apply selfdelim_of_req. intros w y Hw.
  exists p_tc, (rs_req w), (negb (persistent 1 (map trimf (xw_fs w)))). exact (rfc_sends_roundtrip w y Hw).
Qed.

Theorem rfc_sends_nonempty : NonEmptyW xwrite xw_bytes RfcSends.
Proof. intros w _. unfold xw_bytes. rewrite length_app. cbn. lia. Qed.

Theorem hs_h1v2_no : HSNo (GCompliant RfcSends) gx_n (gobs xw_bytes).
Proof. exact (hs_h1_reduction _ _ _ rfc_sends_selfdelim rfc_sends_nonempty). Qed.

Corollary hs_h1v2_not_yes : ~ HSYes (GCompliant RfcSends) gx_n (gobs xw_bytes).
Proof. apply hs_no_iff. exact hs_h1v2_no. Qed.

(** ** HS14: H1-v1 (and the OWS layer) inside H1-v2, with the same bytes

    A [qwrite] spells every chunk size with its function [qw_hx], writes
    no chunk for empty data, ends with "0" and no extension. *)
Definition of_chunks (hx : nat -> bytes) (cs : list bytes) : list chunk3 :=
  map (fun d => (hx (length d), [], d)) (filter (fun d => negb (is_nil d)) cs).

Definition of_qw (w : qwrite) : xwrite :=
  mkXw (qw_m w) (qw_t w) (qw_fs w)
       (match qw_fr w with QLen => XLen | QChunk cs tr => XChunk (of_chunks (qw_hx w) cs) [x30] [] tr end)
       (qw_body w).

Lemma of_chunks_bytes hx cs : flat_map xch_bytes (of_chunks hx cs) = flat_map (chunk1 hx) cs.
Proof.
  unfold of_chunks. induction cs as [|d cs IH]; [reflexivity|].
  destruct d as [|b d]; cbn [filter is_nil negb map flat_map chunk1 xch_bytes app]; [exact IH|rewrite IH; reflexivity].
Qed.

Lemma of_chunks_data hx cs : concat (map c3_data (of_chunks hx cs)) = concat cs.
Proof.
  unfold of_chunks. induction cs as [|d cs IH]; [reflexivity|].
  destruct d as [|b d]; cbn [filter is_nil negb map concat c3_data snd app]; [exact IH|rewrite IH; reflexivity].
Qed.

Lemma of_chunks_ok hx cs : hx_ok hx -> forallb xch_ok (of_chunks hx cs) = true.
Proof.
  intros Hx. unfold of_chunks. induction cs as [|d cs IH]; [reflexivity|]. destruct d as [|b d]; [exact IH|].
  cbn [filter is_nil negb map forallb]. rewrite IH.
  destruct (Hx (length (b :: d)) ltac:(cbn; lia)) as [Hs Hv]. cbn [xch_ok].
  apply matchb_spec in Hs. rewrite Hs, Hv, Nat.eqb_refl. reflexivity.
Qed.

Theorem of_qw_bytes w : xw_bytes (of_qw w) = qw_bytes w.
Proof.
  destruct w as [hx m t fs [|cs tr] body]; [reflexivity|].
  unfold xw_bytes, qw_bytes, qser, of_qw. cbn [xw_m xw_t xw_fs xw_fr xw_body qw_hx qw_m qw_t qw_fs qw_fr qw_body xpayload qpayload].
  unfold xchunks, chunk_enc. rewrite of_chunks_bytes. reflexivity.
Qed.

Theorem of_xw_sends w : xw_ok w -> RfcSends (of_qw w) /\ rs_req (of_qw w) = xw_req w.
Proof.
  intros (Hx & Hok & Hfr). destruct w as [hx m t fs [|cs tr] body];
    unfold RfcSends, rs_req, xw_req, of_qw in *;
    cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body qfr_ok qtr xtr xfr_ok xw_m xw_t xw_fs xw_fr xw_body] in Hx, Hok, Hfr |- *.
  - split; [split; [exact Hok|exact Hfr]|reflexivity].
  - destruct Hfr as (Hte & Hcl & Hcs & Htr0).
    assert (Htr : forallb xfield_ok tr = true) by (apply forallb_field_xfield; exact Htr0).
    assert (Ee : te_elems (map trimf fs) = [s_chunked]) by (unfold te_elems; rewrite Hte; vm_compute; reflexivity).
    split; [split; [exact Hok|]|].
    + repeat split.
      * rewrite Ee. discriminate.
      * rewrite Ee. constructor; [apply matchb_spec; reflexivity|constructor].
      * rewrite Ee. reflexivity.
      * exact Hcl.
      * unfold te_once. rewrite Ee. reflexivity.
      * rewrite of_chunks_data. exact Hcs.
      * apply of_chunks_ok. exact Hx.
      * exact Htr.
    + unfold rs_req, xw_req. cbn. rewrite (map_trimf_id tr Htr0). reflexivity.
Qed.

Corollary of_qw_sends w : qw_ok w -> RfcSends (of_qw w).
Proof. intros Hw. exact (proj1 (of_xw_sends w (h1v1_in_h1v2 w Hw))). Qed.

(** ** H1-v2 is strictly larger, and not empty

    [xw_ext] is a framing-layer witness (HS-F07): it shows the extended
    framing syntax (codings before chunked, size spellings, extensions,
    last chunk, trailer OWS) is in the domain, accepted by a profile and
    bounded correctly.  Its content "ab" is not a gzip stream; the model
    does not interpret transfer codings other than chunked, so it is no
    evidence about a compliant execution under the full semantics of gzip.
    [xw_chk] below is a witness that needs no content-coding semantics. *)

Definition s_gzip_chunked : bytes := [x67; x7a; x69; x70; x2c; x20; x63; x68; x75; x6e; x6b; x65; x64].

(** "POST / HTTP/1.1", "Host: a ", "Transfer-Encoding: gzip, chunked",
    one chunk "ab" with size "002" and extension ";x=y", last chunk "00",
    trailer " t:  1 " with OWS. *)
Definition xw_ext : xwrite :=
  mkXw s_POST [x2f] [(s_Host, [x20; x61; x20]); (s_TE, s_gzip_chunked)]
       (XChunk [([x30; x30; x32], [x3b; x78; x3d; x79], [x61; x62])] [x30; x30] [] [([x74], [x20; x20; x31; x20])])
       [x61; x62].

Lemma xw_ext_ok : RfcSends xw_ext.
Proof.
  split; [vm_compute; reflexivity|].
  cbn [xw_fs xw_fr xw_body xw_ext xfr_ok]. unfold te_frames, te_once.
  repeat split; try (vm_compute; reflexivity).
  - vm_compute. discriminate.
  - change (te_elems (map trimf [(s_Host, [x20; x61; x20]); (s_TE, s_gzip_chunked)]))
      with [[x67; x7a; x69; x70]; s_chunked].
    constructor; [apply matchb_spec; reflexivity|constructor; [apply matchb_spec; reflexivity|constructor]].
Qed.

(** The strict profile, another RFC recipient, rejects this write
    (501, transfer coding not implemented): H1-v2 contains writes that some
    compliant recipients refuse, and the NO theorem covers them, since a
    refusal takes no request. *)
Theorem xw_ext_strict_rejects : spec strict (xw_bytes xw_ext) = OReject 501.
Proof. vm_compute. reflexivity. Qed.

(** HS14, HS-F06.  [h1v2_strictly_larger] is a statement about the
    structured sender domains: [xw_ext] is not the translation of any
    write of the OWS layer (so of no H1-v1 write).  [h1v2_bytes_strictly_larger]
    is the byte-language statement: no write of the OWS layer (so no H1-v1
    write) has the bytes of [xw_ext], because [strict] reads every such
    write back ([xw_roundtrip]) and rejects [xw_ext] ([xw_ext_strict_rejects]).
    With [of_qw_bytes] this gives Bytes(H1-v1) ⊆ Bytes(OWS layer) ⊊ Bytes(H1-v2). *)
Theorem h1v2_strictly_larger : RfcSends xw_ext /\ forall w, xw_ok w -> of_qw w <> xw_ext.
Proof.
  split; [exact xw_ext_ok|]. intros w Hw E. destruct Hw as (_ & _ & Hfr).
  assert (Efs : qw_fs w = xw_fs xw_ext) by (rewrite <- E; reflexivity).
  destruct w as [hx m t fs [|cs tr] body]; cbn in Efs, Hfr; subst fs; unfold of_qw in E; cbn in E; [discriminate E|].
  destruct Hfr as (Hte & _). vm_compute in Hte. discriminate Hte.
Qed.

Theorem h1v2_bytes_strictly_larger : RfcSends xw_ext /\ forall w, xw_ok w -> qw_bytes w <> xw_bytes xw_ext.
Proof.
  split; [exact xw_ext_ok|]. intros w Hw E.
  pose proof (xw_roundtrip w [] Hw) as H. rewrite app_nil_r, E in H.
  destruct (spec_complete strict _ _ _ _ H) as (r' & c' & Es & _).
  rewrite xw_ext_strict_rejects in Es. discriminate Es.
Qed.

Corollary h1v1_bytes_in_h1v2 w : qw_ok w -> exists v, RfcSends v /\ xw_bytes v = qw_bytes w.
Proof. intros Hw. exists (of_qw w). split; [exact (of_qw_sends w Hw)|apply of_qw_bytes]. Qed.

(** A witness with no content coding (HS-F07): "POST / HTTP/1.1",
    "Host: a " with OWS, "Transfer-Encoding: chunked", one chunk "ab" with
    size "002" and extension ";x=y", last chunk "00", trailer " t:  1 ".
    Nothing in it depends on the meaning of a coding other than chunked;
    the strict profile accepts it, so its read-back needs no recipient
    choice beyond [strict]. *)
Definition xw_chk : xwrite :=
  mkXw s_POST [x2f] [(s_Host, [x20; x61; x20]); (s_TE, s_chunked)]
       (XChunk [([x30; x30; x32], [x3b; x78; x3d; x79], [x61; x62])] [x30; x30] [] [([x74], [x20; x20; x31; x20])])
       [x61; x62].

Lemma xw_chk_ok : RfcSends xw_chk.
Proof.
  split; [vm_compute; reflexivity|].
  cbn [xw_fs xw_fr xw_body xw_chk xfr_ok]. unfold te_frames, te_once.
  repeat split; try (vm_compute; reflexivity).
  - vm_compute. discriminate.
  - change (te_elems (map trimf [(s_Host, [x20; x61; x20]); (s_TE, s_chunked)])) with [s_chunked].
    constructor; [apply matchb_spec; reflexivity|constructor].
Qed.

Theorem xw_chk_strict_accepts : exists r c, spec strict (xw_bytes xw_chk) = OAccept r [] c.
Proof. eexists; eexists. vm_compute. reflexivity. Qed.

Definition t_v2c : gexec xwrite := GX 1 (fun _ => [xw_chk; of_qw w_get]) (fun _ => be_spec strict) (fun _ => 3).

Theorem hs_h1v2c_nonvacuous :
  GCompliant RfcSends t_v2c /\ (forall k, k <= 1 -> length (hr (gobs xw_bytes t_v2c k)) = 2) /\
  ~ ChainSmuggling (gobs xw_bytes t_v2c) 1.
Proof.
  assert (C : GCompliant RfcSends t_v2c).
  { intros k _. split.
    - constructor; [exact xw_chk_ok|constructor; [exact (of_qw_sends _ w_get_ok)|constructor]].
    - exact (spec_reader_compliant strict eq_refl). }
  split; [exact C|]. split; [intros k _; vm_compute; reflexivity|exact (hs_h1v2_no _ C)].
Qed.

Definition t_v2x : gexec xwrite := GX 1 (fun _ => [xw_ext; of_qw w_get]) (fun _ => be_spec p_tc) (fun _ => 3).

Theorem hs_h1v2x_nonvacuous :
  GCompliant RfcSends t_v2x /\ (forall k, k <= 1 -> length (hr (gobs xw_bytes t_v2x k)) = 2) /\
  ~ ChainSmuggling (gobs xw_bytes t_v2x) 1.
Proof.
  assert (C : GCompliant RfcSends t_v2x).
  { intros k _. split.
    - constructor; [exact xw_ext_ok|constructor; [exact (of_qw_sends _ w_get_ok)|constructor]].
    - exact (spec_reader_compliant p_tc eq_refl). }
  split; [exact C|]. split; [intros k _; vm_compute; reflexivity|exact (hs_h1v2_no _ C)].
Qed.
