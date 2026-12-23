(** * HS13-HS18 (file HSSend): a sender relation taken from the RFC 9112 field-line grammar

    H1-v1 ([HSDomain]) writes every field line as [name:value] with no
    optional whitespace ([H1Ser.field_ok] requires [trim v = v]).  RFC 9112
    §5.1 defines

        field-line = field-name ":" OWS field-value OWS

    and RFC 9110 §5.6.3 lets a sender put optional whitespace there.  This
    file widens the sender to the grammar itself, with the request-line,
    the framing and the Host rule unchanged.

    - [xfield_ok (n, v)]: [n] is a [field_name] and the raw text [v] after
      the colon matches [field_line_rest], which is exactly
      [OWS *field-content OWS] ([Grammar.field_line_rest_g]).  The field
      the line carries is [(n, trim v)] ([trimf]).
    - [xw_ok w]: the request elements as [ReqFwd.qser_ok] (method, target,
      no CONNECT), every field line [xfield_ok], exactly one Host and the
      framing rules of [ReqFwd.qfr_ok] read on the carried fields.  These
      are the same RFC sender MUSTs as H1-v1, read on the field values
      the RFC defines, not on the raw line text.
    - [xw_roundtrip]: the strict profile reads the written bytes back as
      the request with the carried fields and stops right at their end.
    - [selfdelim_of_req]: any sender class whose writes one RFC profile
      reads back with the right remainder satisfies [HSMain.SelfDelim];
      [xw_selfdelim] is the instance.  [hs_h1v2_no]: NO on the domain
      H1-v2 (this sender, recipients inside [Allowed]).
    - [h1v1_in_h1v2]: every H1-v1 write is an H1-v2 write with the same
      bytes ([qw_xw]); [h1v2_strict]: H1-v2 is strictly larger, it
      contains a write with OWS around a field value ([xw_ows_ok]).
    - [xw_nonempty]: H1-v2 writes are never empty (HS15).

    Chunk extensions, OWS inside trailer lines and transfer codings other
    than [chunked] stay outside H1-v2 (docs/hs-ii-a-v1.md, HS11). *)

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

(** A chunk is its extension text and its data; an empty data chunk is not
    written (a zero size ends the content). *)
Definition xchunk1 (hx : nat -> bytes) (c : bytes * bytes) : bytes :=
  match snd c with [] => [] | _ :: _ => hx (length (snd c)) ++ fst c ++ CRLF_b ++ snd c ++ CRLF_b end.

Definition xchunk_enc (hx : nat -> bytes) (cs : list (bytes * bytes)) (le : bytes) (tr : list field) : bytes :=
  flat_map (xchunk1 hx) cs ++ x30 :: le ++ CRLF_b ++ flat_map ser_field tr ++ CRLF_b.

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

Theorem xchunk_roundtrip hx cs le tr y : hx_ok hx -> forallb (fun c => ext_ok (fst c)) cs = true ->
  ext_ok le = true -> forallb xfield_ok tr = true ->
  Chunked strict (xchunk_enc hx cs le tr ++ y) (concat (map snd cs)) (map trimf tr) y.
Proof.
  intros Hx Hcs Hle Htr. unfold ext_ok in *. apply matchb_spec in Hle. induction cs as [|[e d] cs IH].
  - assert (E : xchunk_enc hx [] le tr ++ y = (x30 :: le) ++ CR :: LF :: (flat_map ser_field tr ++ CRLF_b ++ y))
      by (unfold xchunk_enc, CRLF_b; cbn [flat_map]; repeat (cbn [app]; repeat rewrite <- app_assoc); reflexivity).
    rewrite E. cbn [concat map].
    assert (Hz : matches zeros [x30]) by (apply matchb_spec; reflexivity).
    apply (C_last strict _ (flat_map ser_field tr ++ CRLF_b ++ y) [x30] le).
    + apply (line_strict_chunk (x30 :: le)). constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_chunk_ext Hle)].
    + exact Hz.
    + exact Hle.
    + change (map trimf tr) with ([] ++ map trimf tr). apply xser_trailer_ok; [reflexivity|exact Htr].
  - cbn [forallb fst] in Hcs. apply andb_true_iff in Hcs as [He Hcs]. apply matchb_spec in He.
    specialize (IH Hcs). unfold xchunk_enc in IH |- *. cbn [flat_map concat map snd]. destruct d as [|b d'].
    + cbn [xchunk1 snd app]. exact IH.
    + destruct (Hx (length (b :: d')) ltac:(simpl; lia)) as [Hs Hv].
      rewrite <- (app_assoc (xchunk1 hx (e, b :: d'))).
      set (hs := hx (length (b :: d'))) in *.
      set (rest := flat_map (xchunk1 hx) cs ++ x30 :: le ++ CRLF_b ++ flat_map ser_field tr ++ CRLF_b) in *.
      assert (E : (xchunk1 hx (e, b :: d') ++ rest) ++ y =
                  (hs ++ e) ++ CR :: LF :: ((b :: d') ++ CR :: LF :: (rest ++ y))).
      { unfold xchunk1. cbn [snd fst]. fold hs. unfold CRLF_b. rewrite <- ?app_assoc. cbn [app].
        rewrite <- ?app_assoc. reflexivity. }
      rewrite E. eapply C_chunk.
      * apply line_strict_chunk. apply Forall_app.
        split; [exact (alpha_ok_sound _ _ _ lff_chunk_size Hs)|exact (alpha_ok_sound _ _ _ lff_chunk_ext He)].
      * exact Hs.
      * exact He.
      * rewrite Hv. simpl. lia.
      * symmetry. exact Hv.
      * reflexivity.
      * exact IH.
Qed.

(** ** RfcSends: the H1-v2 sender *)

Inductive xfr := XLen | XChunk (cs : list (bytes * bytes)) (le : bytes) (tr : list field).

Record xwrite := mkXw { xw_hx : nat -> bytes; xw_m : bytes; xw_t : bytes; xw_fs : list field; xw_fr : xfr; xw_body : bytes }.

Definition xpayload (hx : nat -> bytes) (fr : xfr) (body : bytes) : bytes :=
  match fr with XLen => body | XChunk cs le tr => xchunk_enc hx cs le tr end.

Definition xtr (fr : xfr) : list field := match fr with XLen => [] | XChunk _ _ tr => map trimf tr end.

Definition xw_bytes (w : xwrite) : bytes :=
  xw_m w ++ SP :: xw_t w ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field (xw_fs w) ++ CRLF_b ++
  xpayload (xw_hx w) (xw_fr w) (xw_body w).

Definition xfr_ok (gs : list field) (fr : xfr) (body : bytes) : Prop :=
  match fr with
  | XLen => field_values s_transfer_encoding gs = [] /\ cl_ok gs body = true
  | XChunk cs le tr =>
      field_values s_transfer_encoding gs = [s_chunked] /\ field_values s_content_length gs = [] /\
      concat (map snd cs) = body /\ forallb (fun c => ext_ok (fst c)) cs = true /\ ext_ok le = true /\
      forallb xfield_ok tr = true
  end.

(** HS13: the sender relation of H1-v2. *)
Definition RfcSends (w : xwrite) : Prop :=
  hx_ok (xw_hx w) /\ xser_ok (xw_m w) (xw_t w) (xw_fs w) = true /\ xfr_ok (map trimf (xw_fs w)) (xw_fr w) (xw_body w).

Definition rs_req (w : xwrite) : request :=
  mkRequest (xw_m w) (xw_t w) (1, 1) (map trimf (xw_fs w)) (xw_body w) (xtr (xw_fr w)).

Theorem rfc_sends_roundtrip w y : RfcSends w ->
  Req strict (xw_bytes w ++ y) (rs_req w) y (negb (persistent 1 (map trimf (xw_fs w)))).
Proof.
  destruct w as [hx m t fs fr body]. unfold RfcSends, xw_bytes, rs_req. cbn [xw_hx xw_m xw_t xw_fs xw_fr xw_body].
  intros (Hx & Hok & Hfr). unfold xser_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] Htg] Hfs] Hho] Hcn].
  apply matchb_spec in Hm, Ht.
  set (gs := map trimf fs) in *.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  assert (Hb : Body strict 1 gs (xpayload hx fr body ++ y) body (xtr fr) y false).
  { destruct fr as [|cs le tr]; cbn [xpayload xtr] in *.
    - destruct Hfr as [Hte Hcl]. unfold cl_ok in Hcl.
      destruct (field_values s_content_length gs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
      + apply is_nil_true in Hcl. subst body. cbn [app]. apply B_none; assumption.
      + apply andb_true_iff in Hcl as [Hc Hn]. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn.
        eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
        * discriminate.
        * constructor; [exact Hc|constructor].
        * constructor; [exact Hn|constructor].
        * simpl. lia.
    - destruct Hfr as (Hte & Hcl & Hcs & Hexts & Hle & Htr). subst body.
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
      + apply xchunk_roundtrip; assumption. }
  assert (E : (m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field fs ++ CRLF_b ++ xpayload hx fr body) ++ y =
              (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF ::
              (flat_map ser_field fs ++ CRLF_b ++ xpayload hx fr body ++ y)).
  { repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply R_intro.
  - eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict m t s_HTTP11 Hm Ht Hv).
    + exact (xser_fields_ok fs None [] true (xpayload hx fr body ++ y) eq_refl Hfs).
  - reflexivity.
  - exact Htg.
  - exact Hho.
  - exact (conn_noctl_trim fs Hfs).
  - unfold ReqBody. apply negb_true_iff in Hcn. rewrite Hcn. exact Hb.
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 gs); [reflexivity|discriminate Hc].
Qed.

(** HS18: [SelfDelim] on H1-v2; HS15: nonempty writes; HS19: NO. *)
Theorem rfc_sends_selfdelim : SelfDelim xwrite xw_bytes RfcSends.
Proof.
  apply selfdelim_of_req. intros w y Hw.
  exists strict, (rs_req w), (negb (persistent 1 (map trimf (xw_fs w)))). exact (rfc_sends_roundtrip w y Hw).
Qed.

Theorem rfc_sends_nonempty : NonEmptyW xwrite xw_bytes RfcSends.
Proof. intros w _. unfold xw_bytes. rewrite length_app. cbn. lia. Qed.

Theorem hs_h1v2_no : HSNo (GCompliant RfcSends) gx_n (gobs xw_bytes).
Proof. exact (hs_h1_reduction _ _ _ rfc_sends_selfdelim rfc_sends_nonempty). Qed.

Corollary hs_h1v2_not_yes : ~ HSYes (GCompliant RfcSends) gx_n (gobs xw_bytes).
Proof. apply hs_no_iff. exact hs_h1v2_no. Qed.

(** ** HS14: H1-v1 is a part of H1-v2, with the same bytes *)

Definition of_qw (w : qwrite) : xwrite :=
  mkXw (qw_hx w) (qw_m w) (qw_t w) (qw_fs w)
       (match qw_fr w with QLen => XLen | QChunk cs tr => XChunk (map (pair []) cs) [] tr end) (qw_body w).

Lemma xchunk1_nil hx cs : flat_map (xchunk1 hx) (map (pair []) cs) = flat_map (chunk1 hx) cs.
Proof. induction cs as [|d cs IH]; [reflexivity|]. cbn. rewrite IH. destruct d; reflexivity. Qed.

Lemma concat_snd_pair (cs : list bytes) : concat (map snd (map (pair (@nil byte)) cs)) = concat cs.
Proof. rewrite map_map. cbn. rewrite map_id. reflexivity. Qed.

Lemma forallb_ext_nil (cs : list bytes) : forallb (fun c => ext_ok (fst c)) (map (pair (@nil byte)) cs) = true.
Proof. induction cs as [|d cs IH]; [reflexivity|]. cbn [map forallb fst]. rewrite IH. vm_compute. reflexivity. Qed.

Theorem of_qw_bytes w : xw_bytes (of_qw w) = qw_bytes w.
Proof.
  destruct w as [hx m t fs [|cs tr] body]; [reflexivity|].
  unfold xw_bytes, qw_bytes, qser, of_qw. cbn [xw_m xw_t xw_fs xw_fr xw_body xw_hx qw_hx qw_m qw_t qw_fs qw_fr qw_body xpayload qpayload].
  unfold xchunk_enc, chunk_enc. rewrite xchunk1_nil. reflexivity.
Qed.

Theorem of_qw_sends w : qw_ok w -> RfcSends (of_qw w).
Proof.
  intros Hw. destruct (qw_xw w Hw) as ((Hx & Hok & Hfr) & _).
  destruct Hw as (_ & Hok1 & _). unfold qser_ok in Hok1. rewrite !andb_true_iff in Hok1.
  destruct Hok1 as [[[[[_ _] _] Hfs1] _] _].
  destruct w as [hx m t fs [|cs tr] body]; cbn in *; split; auto; split; auto.
  destruct Hfr as (Hte & Hcl & Hcs & Htr). repeat split; auto.
  - rewrite concat_snd_pair. exact Hcs.
  - apply forallb_ext_nil.
  - apply forallb_field_xfield. exact Htr.
Qed.

(** ** H1-v2 is strictly larger *)

(** "POST / HTTP/1.1", "Host: a ", Transfer-Encoding: chunked, one chunk
    "ab" with the extension ";x=y", trailer " t:  1 " with OWS. *)
Definition xw_ext : xwrite :=
  mkXw hex s_POST [x2f] [(s_Host, [x20; x61; x20]); (s_TE, s_chunked)]
       (XChunk [([x3b; x78; x3d; x79], [x61; x62])] [] [([x74], [x20; x20; x31; x20])]) [x61; x62].

Lemma xw_ext_ok : RfcSends xw_ext.
Proof.
  split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|].
  cbn [xw_fs xw_fr xw_body xw_ext xfr_ok]. repeat split; vm_compute; reflexivity.
Qed.

Theorem h1v2_strictly_larger : RfcSends xw_ext /\ forall w, qw_ok w -> of_qw w <> xw_ext.
Proof.
  split; [exact xw_ext_ok|]. intros w Hw E. destruct Hw as (_ & Hok & _).
  unfold qser_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[_ _] _] Hfs] _] _].
  assert (Efs : qw_fs w = xw_fs xw_ext) by (rewrite <- E; reflexivity).
  rewrite Efs in Hfs. vm_compute in Hfs. discriminate Hfs.
Qed.

Definition t_v2x : gexec xwrite := GX 1 (fun _ => [xw_ext; of_qw w_get]) (fun _ => be_spec strict) (fun _ => 3).

Theorem hs_h1v2x_nonvacuous :
  GCompliant RfcSends t_v2x /\ (forall k, k <= 1 -> length (hr (gobs xw_bytes t_v2x k)) = 2) /\
  ~ ChainSmuggling (gobs xw_bytes t_v2x) 1.
Proof.
  assert (C : GCompliant RfcSends t_v2x).
  { intros k _. split.
    - constructor; [exact xw_ext_ok|constructor; [exact (of_qw_sends _ w_get_ok)|constructor]].
    - exact (spec_reader_compliant strict eq_refl). }
  split; [exact C|]. split; [intros k _; vm_compute; reflexivity|exact (hs_h1v2_no _ C)].
Qed.
