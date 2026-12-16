(** * Go 1.27.5 net/http as an HTTP/1.1 receiver: the model and its theorems

    [GoProfile.v] is data: the RFC choice Go's server makes at each
    decision point.  This file turns it into a reading relation [GoReq],
    as [EnvoyReq.v] does for Envoy, and proves what the pair theorems need
    from it.  Go is read from source (tag go1.27.5); there is no channel
    from Go to Rocq here, so the relation is a model built from the
    profile, and the theorems hold for Go to the extent the profile
    describes it ([docs/go-profile.md]).

    The relation [GoReq] is [Spec.Req] for [go_profile] with these
    changes, each one a place where Go reads more than the RFC:

    - the request line ([GReqLine]): the target is any non-empty run of
      bytes that are visible ASCII or obs-text (url.ParseRequestURI only
      refuses CTL and SP; G1), and its form is not checked against the
      method (asterisk-form for any method, G9); a bare CR before the
      request line is skipped ([XReqLine.XL_cr], after a POST only; G6);
    - no Host check: Go takes any Host made of [validHostByte] bytes
      (G2), and the relation is wider still;
    - chunked content ([GChunked]): the chunk-size line carries any
      extension that starts with ";", SP or HTAB ([go_cdev], G3), and the
      trailer section is a run of non-empty lines, whatever their grammar
      (names with SP are taken, G7);
    - the body ([GBody]): Transfer-Encoding is looked at on HTTP/1.1 only;
      on HTTP/1.0 it is ignored and the content is framed by
      Content-Length (G4); a CONNECT request has content like any other
      (G8);
    - the connection: Transfer-Encoding with Content-Length does not
      force a close (G5); CONNECT always closes.

    The relation is wider than Go (every limit only rejects: the version,
    Host presence and count, Content-Length syntax and size, the
    chunk-size digit count, the 4096-byte chunk line, the 16 KiB of
    chunk overhead, the trailer peek), which is the safe direction for
    the pair theorems: whatever Go reads, the relation reads.

    Results:

    - [go_fields_write], [go_chunked_write]: the field lines and chunks a
      forwarding intermediary writes are read as written.
    - [go_write]: Go reads a forwarded write whose target is visible
      ASCII ([NgxTomcat.qw_ok_vis]) exactly: method, target, field
      section and content, and stops at the boundary.
    - [go_be], [go_faithful]: the class of Go back ends and the
      faithfulness of every member.
    - limits proved over every input: [go_body_te_other] (a
      Transfer-Encoding on HTTP/1.1 that is not one "chunked").
    - the deviations, each with a witness, [go_d1_witness] ...
      [go_d9_witness]; [go_d4_witness] and [go_d8_witness] are two
      accepting readings that cut the bytes at a different place than
      every RFC receiver that accepts. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Deviation H1Ser FwdSer ReqFwd Pair ReqFwdDev Downgrade.
From FvHttp Require XReqLine Schema GoProfile Expect NgxReqLine HapReqLine HapChunked
  LlhttpReq NgxTomcat NgxChunked NgxReq EnvoyReq.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The model *)

Definition go_p : Profile := GoProfile.go_profile.
Definition go_rldev : XReqLine.RLDev := XReqLine.mkRLDev [SkipBareCr] [].
Definition go_cdev : ChunkDev := GoProfile.go_cdev.

(** A target byte: visible ASCII or obs-text.  url.ParseRequestURI
    refuses CTL (and the request line cannot hold SP in the target). *)
Definition go_tbyte (b : byte) : bool := XReqLine.vis_byte b || (128 <=? bnat b).

Definition go_target (t : bytes) : Prop := t <> [] /\ forallb go_tbyte t = true.

(** RQ:1040 parseRequestLine, RQ:830 ParseHTTPVersion ("HTTP/" DIGIT
    "." DIGIT), RQ:857 validMethod (a token). *)
Inductive GReqLine : bytes -> reqline -> Prop :=
| GRL m t v :
    matches method_r m -> go_target t -> matches HTTP_version v ->
    GReqLine (m ++ SP :: t ++ SP :: v) (m, t, version_of v).

Definition GHead (x : bytes) (rl : reqline) (fs : list field) (x' : bytes) : Prop :=
  exists x0 c x1, XReqLine.XLead go_rldev go_p x x0 /\ pline go_p PStart x0 = LOk c x1 /\
    GReqLine c rl /\ Fields go_p PFields None true x1 fs x'.

(** The trailer section (TR:930 readTrailer): any non-empty lines, then
    an empty line.  Trailers are not kept. *)
Inductive GTrailer : bytes -> bytes -> Prop :=
| GT_end x x' : pline go_p PTrailer x = LOk [] x' -> GTrailer x x'
| GT_line x b c x1 x' : pline go_p PTrailer x = LOk (b :: c) x1 -> GTrailer x1 x' -> GTrailer x x'.

(** CH:41 beginChunk and CH:92 Read: a chunk line (CRLF only, no other
    CR), the data, and exactly CRLF after it. *)
Inductive GChunked : bytes -> bytes -> bytes -> Prop :=
| GC_last x x1 zs ext x' :
    line false (bare_cr_chunk go_p) x = LOk (zs ++ ext) x1 ->
    matches zeros zs -> chunk_ext_ok go_cdev ext ->
    GTrailer x1 x' ->
    GChunked x [] x'
| GC_chunk x x1 hs ext d x2 data x' :
    line false (bare_cr_chunk go_p) x = LOk (hs ++ ext) x1 ->
    matches chunk_size hs -> chunk_ext_ok go_cdev ext ->
    0 < hex_value hs -> length d = hex_value hs -> x1 = d ++ CR :: LF :: x2 ->
    GChunked x2 data x' ->
    GChunked x (d ++ data) x'.

(** TR:646: Transfer-Encoding counts on HTTP/1.1 and later only. *)
Definition te_go (minor : nat) (fs : list field) : bool :=
  (1 <=? minor) && negb (is_nil_list (field_values s_transfer_encoding fs)).

(** TR:499 readTransfer for a request: chunked if the one
    Transfer-Encoding value is "chunked" (any Content-Length is then
    dropped); otherwise Content-Length; otherwise no content. *)
Inductive GBody (minor : nat) (fs : list field) : bytes -> bytes -> bytes -> Prop :=
| GB_chunked x v body x' :
    1 <= minor -> field_values s_transfer_encoding fs = [v] -> lower v = s_chunked ->
    GChunked x body x' ->
    GBody minor fs x body x'
| GB_length x n body x' :
    te_go minor fs = false ->
    cl_elems (field_values s_content_length fs) <> [] ->
    Forall (matches content_length) (cl_elems (field_values s_content_length fs)) ->
    Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs)) ->
    x = body ++ x' -> length body = n ->
    GBody minor fs x body x'
| GB_none x :
    te_go minor fs = false -> field_values s_content_length fs = [] ->
    GBody minor fs x [] x.

Definition s_PRI : bytes := [x50; x52; x49].

(** One request.  The connection may stay open only if [persistent]
    holds and the method is not CONNECT (SV:1432).  [GR_pri] is
    "PRI * HTTP/2.0", which SV:1125 lets through to the handler and after
    which the server closes the connection (RQ:1189). *)
Inductive GoReq : bytes -> request -> bytes -> bool -> Prop :=
| GR_intro x m t maj minor fs x1 body x' close :
    GHead x (m, t, (maj, minor)) fs x1 ->
    maj = 1 ->
    GBody minor fs x1 body x' ->
    (close = false -> persistent minor fs = true /\ bytes_eqb m s_CONNECT = false) ->
    GoReq x (mkRequest m t (maj, minor) fs body []) x' close
| GR_pri x fs x1 body :
    GHead x (s_PRI, [x2a], (2, 0)) fs x1 ->
    GoReq x (mkRequest s_PRI [x2a] (2, 0) fs body []) [] true.

(** ** Field lines as an intermediary writes them *)

Lemma go_ws_colon pos : ws_colon_at go_p pos = false.
Proof. destruct pos; reflexivity. Qed.

Lemma go_fvalue pos r : fvalue go_p pos r = r.
Proof. destruct pos; reflexivity. Qed.

Lemma go_line pos c y : HapReqLine.all HapReqLine.nocrlf c ->
  forall c' y', pline go_p pos (c ++ CR :: LF :: y) = LOk c' y' -> c' = c /\ y' = y.
Proof. intros H. apply LlhttpReq.line_any. exact H. Qed.

Lemma go_flush_written pos n v : field_ok_ctl (n, v) = true ->
  forall o, flush go_p pos (Some (n, v)) = Some o -> o = [(n, v)].
Proof.
  intros Hf o E. destruct (EnvoyReq.field_line_shape n v Hf) as (_ & _ & _ & _ & Ht & _).
  unfold flush in E. rewrite go_fvalue in E.
  destruct (matchb (frule go_p pos) v); [|discriminate E]. injection E as <-. rewrite Ht. reflexivity.
Qed.

(** Go reads the written field lines as written: no line of a write is
    a continuation, and the section ends at the written empty line. *)
Theorem go_fields_write pos fs : forall cur first z fs' z',
  forallb field_ok_ctl fs = true ->
  Fields go_p pos cur first (flat_map ser_field fs ++ CRLF_b ++ z) fs' z' ->
  z' = z /\ exists o, flush go_p pos cur = Some o /\ fs' = o ++ fs.
Proof.
  induction fs as [|[n v] fs IH]; intros cur first z fs' z' Hok HF.
  - cbn [flat_map app CRLF_b] in HF.
    inversion HF as [cur0 first0 x x' o E Hfl | cur0 first0 x x1 n' r o fs0 x' E _ _ _
                    | cur0 first0 x x1 n' w r o fs0 x' Hwc _ _ _ _ _ _
                    | x x1 b c fs0 x' Hcw _ _ _ | first0 x x1 n' r b c k fs0 x' _ E _ _]; subst.
    + destruct (go_line pos [] z (Forall_nil _) _ _ E) as [_ ->].
      split; [reflexivity|]. exists fs'. rewrite app_nil_r. auto.
    + destruct (go_line pos [] z (Forall_nil _) _ _ E) as [Hc _]. destruct n'; discriminate Hc.
    + rewrite go_ws_colon in Hwc. discriminate Hwc.
    + discriminate Hcw.
    + destruct (go_line pos [] z (Forall_nil _) _ _ E) as [Hc _]. discriminate Hc.
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hf Hfs].
    destruct (EnvoyReq.field_line_shape n v Hf) as (Hn & Hne & Hl & Hcr & Ht & Hnc).
    rewrite EnvoyReq.ser_cons in HF.
    inversion HF as [cur0 first0 x x' o E Hfl | cur0 first0 x x1 n' r o fs0 x' E Hn' Hfl HF'
                    | cur0 first0 x x1 n' w r o fs0 x' Hwc _ _ _ _ _ _
                    | x x1 b c fs0 x' Hcw _ _ _ | first0 x x1 n' r b c k fs0 x' _ E Hb _]; subst.
    + destruct (go_line pos _ _ Hl _ _ E) as [Hc _]. destruct n; [congruence|discriminate Hc].
    + destruct (go_line pos _ _ Hl _ _ E) as [Hc ->].
      pose proof (alpha_ok_sound _ _ _ EnvoyReq.name_not_colon Hn') as Hn'c.
      destruct (first_sep EnvoyReq.is_colon n' n COLON COLON r v (EnvoyReq.no_colon _ Hn'c)
                  (EnvoyReq.no_colon _ Hnc) eq_refl eq_refl Hc) as (-> & _ & ->).
      destruct (IH (Some (n, v)) false z fs0 z' Hfs HF') as [-> (o' & Ho' & ->)].
      rewrite (go_flush_written pos n v Hf o' Ho').
      split; [reflexivity|]. exists o. split; [exact Hfl|]. reflexivity.
    + rewrite go_ws_colon in Hwc. discriminate Hwc.
    + discriminate Hcw.
    + destruct (go_line pos _ _ Hl _ _ E) as [Hc _].
      destruct n as [|a n0]; [congruence|]. cbn [app] in Hc. injection Hc as -> _.
      pose proof (first_ok_sound _ _ _ _ EnvoyReq.name_first Hn) as Ha.
      unfold EnvoyReq.not_spht in Ha. rewrite Hb in Ha. discriminate Ha.
Qed.

Corollary go_fields_write0 fs z fs' z' :
  forallb field_ok_ctl fs = true ->
  Fields go_p PFields None true (flat_map ser_field fs ++ CRLF_b ++ z) fs' z' -> fs' = fs /\ z' = z.
Proof.
  intros Hok HF. destruct (go_fields_write PFields fs None true z fs' z' Hok HF) as [-> (o & Ho & ->)].
  injection Ho as <-. auto.
Qed.

(** The trailer section of a write ends at its empty line. *)
Lemma go_trailer_write tr : forall y y',
  forallb field_ok_ctl tr = true -> GTrailer (flat_map ser_field tr ++ CRLF_b ++ y) y' -> y' = y.
Proof.
  induction tr as [|[n v] tr IH]; intros y y' Hok HT.
  - cbn [flat_map app CRLF_b] in HT.
    inversion HT as [x x' E | x b c x1 x' E _]; subst.
    + destruct (go_line PTrailer [] y (Forall_nil _) _ _ E) as [_ ->]. reflexivity.
    + destruct (go_line PTrailer [] y (Forall_nil _) _ _ E) as [Hc _]. discriminate Hc.
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hf Hfs].
    destruct (EnvoyReq.field_line_shape n v Hf) as (_ & Hne & Hl & _).
    rewrite EnvoyReq.ser_cons in HT.
    inversion HT as [x x' E | x b c x1 x' E HT']; subst.
    + destruct (go_line PTrailer _ _ Hl _ _ E) as [Hc _]. destruct n; [congruence|discriminate Hc].
    + destruct (go_line PTrailer _ _ Hl _ _ E) as [_ ->]. exact (IH y y' Hfs HT').
Qed.

(** ** Chunks as an intermediary writes them *)

(** The chunk-line vocabulary is Envoy's ([EnvoyProfile.envoy_cdev]). *)
Lemma go_cdev_env : go_cdev = EnvoyReq.env_cdev.
Proof. reflexivity. Qed.

Theorem go_chunked_write hx cs tr : hx_ok hx -> forallb field_ok_ctl tr = true ->
  forall y d y', GChunked (chunk_enc hx cs tr ++ y) d y' -> d = concat cs /\ y' = y.
Proof.
  intros Hx Htr. induction cs as [|d0 cs IH]; intros y d y' HC.
  - unfold chunk_enc in HC. cbn [flat_map app CRLF_b] in HC.
    change (x30 :: CR :: LF :: (flat_map ser_field tr ++ [CR; LF]) ++ y)
      with ([x30] ++ CR :: LF :: (flat_map ser_field tr ++ CRLF_b ++ y)) in HC.
    rewrite <- app_assoc in HC.
    inversion HC as [x x1 zs ext x' E Hz He HT | x x1 hs ext d' x2 data x' E Hs He Hp _ _ _]; subst.
    + destruct (LlhttpReq.line_any _ _ _ _ (Forall_cons _ (eq_refl : HapReqLine.nocrlf x30 = true) (Forall_nil _)) _ _ E) as [_ ->].
      rewrite (go_trailer_write tr y y' Htr HT). auto.
    + destruct (LlhttpReq.line_any _ _ _ _ (Forall_cons _ (eq_refl : HapReqLine.nocrlf x30 = true) (Forall_nil _)) _ _ E) as [Ec _].
      rewrite go_cdev_env in He.
      destruct (EnvoyReq.chunk_line_write [x30] hs ext (Forall_cons x30 (eq_refl : is_hexdig x30 = true) (Forall_nil _)) Hs He Ec) as [-> _].
      vm_compute in Hp. lia.
  - destruct d0 as [|b0 d0'].
    + unfold chunk_enc in HC. cbn [flat_map chunk1 app] in HC. destruct (IH y d y' HC) as [-> ->]. auto.
    + destruct (Hx (length (b0 :: d0')) ltac:(cbn; lia)) as [Hsz Hval].
      destruct (HapChunked.hex_of_size _ Hsz) as [_ Hh].
      assert (Ein : chunk_enc hx ((b0 :: d0') :: cs) tr ++ y =
                    hx (length (b0 :: d0')) ++ CR :: LF :: ((b0 :: d0') ++ CR :: LF :: (chunk_enc hx cs tr ++ y))).
      { unfold chunk_enc. cbn [flat_map]. unfold chunk1, CRLF_b.
        rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. }
      pose proof (eq_rect _ (fun z => GChunked z d y') HC _ Ein) as HC2. clear HC. rename HC2 into HC.
      inversion HC as [x x1 zs ext x' E Hz He HT | x x1 hs ext d' x2 data x' E Hs He Hp Hl E1 HC']; subst.
      * destruct (LlhttpReq.line_any _ _ _ _ (EnvoyReq.all_hex_nocrlf _ Hh) _ _ E) as [Ec _].
        rewrite go_cdev_env in He.
        destruct (EnvoyReq.chunk_line_write _ zs ext Hh (HapChunked.zeros_size zs Hz) He Ec) as [Ez _].
        rewrite <- Ez, (HapChunked.zeros_value zs Hz) in Hval. cbn in Hval. lia.
      * destruct (LlhttpReq.line_any _ _ _ _ (EnvoyReq.all_hex_nocrlf _ Hh) _ _ E) as [Ec E1].
        rewrite go_cdev_env in He.
        destruct (EnvoyReq.chunk_line_write _ hs ext Hh Hs He Ec) as [Ehs _].
        rewrite Ehs, Hval in Hl.
        destruct (EnvoyReq.app_same_len (b0 :: d0') (CR :: LF :: (chunk_enc hx cs tr ++ y)) d' (CR :: LF :: x2) (eq_sym E1) (eq_sym Hl))
          as [<- E2].
        injection E2 as E3. subst x2.
        destruct (IH y data y' HC') as [-> ->]. auto.
Qed.

(** ** A whole forwarded request *)

(** The body of a written request, as Go reads it on HTTP/1.1. *)
Lemma go_body_write hx fs fr body y minor body' y' :
  1 <= minor -> hx_ok hx -> qfr_ok fs fr body ->
  GBody minor fs (qpayload hx fr body ++ y) body' y' -> body' = body /\ y' = y.
Proof.
  intros Hmin Hx Hfr HB. destruct fr as [|cs tr]; cbn [qpayload] in HB.
  - destruct Hfr as [Hte Hcl]. unfold cl_ok in Hcl.
    inversion HB as [x v b x' _ Hte' _ _ | x n b x' _ Hne _ Hn Ex Hl | x _ Hcl0]; subst.
    + rewrite Hte in Hte'. discriminate Hte'.
    + destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
      * exfalso. apply Hne. reflexivity.
      * apply andb_true_iff in Hcl as [Hc Hn']. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn'.
        rewrite (cl_elems_single v Hc) in Hn. inversion Hn as [|? ? Hv _]; subst.
        destruct (EnvoyReq.app_same_len body y body' y' Ex ltac:(lia)) as [-> ->]. auto.
    + rewrite Hcl0 in Hcl. apply is_nil_true in Hcl. subst body. auto.
  - destruct Hfr as (Hte & Hcl & Hcs & Htr).
    inversion HB as [x v b x' _ _ _ HC | x n b x' Hte' _ _ _ _ _ | x Hte' _]; subst.
    + destruct (go_chunked_write hx cs tr Hx (forallb_ctl_wider tr Htr) y body' y' HC) as [-> ->]. auto.
    + unfold te_go in Hte'. rewrite Hte in Hte'. destruct minor; [lia|discriminate Hte'].
    + unfold te_go in Hte'. rewrite Hte in Hte'. destruct minor; [lia|discriminate Hte'].
Qed.

Lemma go_tbyte_nonws : forall b, go_tbyte b = true -> is_lenient_ws b = false.
Proof. ReqFwdDev.byte_fact. Qed.

Lemma vis_go_tbyte : forall b, XReqLine.vis_byte b = true -> go_tbyte b = true.
Proof. intros b H. unfold go_tbyte. rewrite H. reflexivity. Qed.

Lemma go_target_nonws t : go_target t -> Forall (fun b => is_lenient_ws b = false) t.
Proof.
  intros [_ H]. apply Forall_forall. intros b Hin.
  apply go_tbyte_nonws. exact (proj1 (forallb_forall _ _) H b Hin).
Qed.

(** The request line of a forwarded request splits one way. *)
Lemma grl_write m t m' t' ver :
  matches method_r m -> forallb XReqLine.vis_byte t = true ->
  GReqLine (m ++ SP :: t ++ SP :: s_HTTP11) (m', t', ver) ->
  m' = m /\ t' = t /\ ver = (1, 1).
Proof.
  intros Hm Hv HX.
  pose proof (NgxTomcat.method_nonws m Hm) as Hmn. pose proof (NgxTomcat.vis_nonws_all t Hv) as Htn.
  remember (m ++ SP :: t ++ SP :: s_HTTP11) as c eqn:Ec. remember (m', t', ver) as rl eqn:Erl.
  destruct HX as [m1 t1 v Hm1 Ht1 Hv1]. injection Erl as <- <- <-.
  pose proof (NgxTomcat.method_nonws m1 Hm1) as Hm1n. pose proof (go_target_nonws t1 Ht1) as Ht1n.
  destruct (first_sep is_lenient_ws m1 m SP SP _ _ Hm1n Hmn NgxTomcat.sp_lws NgxTomcat.sp_lws Ec) as (-> & _ & E1).
  destruct (first_sep is_lenient_ws t1 t SP SP _ _ Ht1n Htn NgxTomcat.sp_lws NgxTomcat.sp_lws E1) as (-> & _ & ->).
  auto.
Qed.

Lemma go_head_write w y m t ver fs x1 :
  NgxTomcat.qw_ok_vis w -> GHead (qw_bytes w ++ y) (m, t, ver) fs x1 ->
  m = qw_m w /\ t = qw_t w /\ ver = (1, 1) /\ fs = qw_fs w /\ x1 = qpayload (qw_hx w) (qw_fr w) (qw_body w) ++ y.
Proof.
  intros ((Hx & Hok & Hfr) & Hvis) Hh.
  destruct w as [hx m0 t0 fs0 fr body]. unfold qw_bytes in *. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  assert (Hm : matches method_r m0).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. apply matchb_spec. tauto. }
  assert (Hfs : forallb field_ok_ctl fs0 = true).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. tauto. }
  destruct (method_nosep m0 Hm) as [Hmne Hmn].
  pose proof (NgxTomcat.vis_Forall t0 Hvis) as Htv.
  assert (Hline : HapReqLine.all HapReqLine.nocrlf (m0 ++ SP :: t0 ++ SP :: s_HTTP11)).
  { unfold HapReqLine.all. apply Forall_app. split; [exact (NgxTomcat.Forall_nosep_nocrlf _ Hmn)|].
    constructor; [reflexivity|]. apply Forall_app.
    split; [eapply Forall_impl; [|exact Htv]; exact NgxTomcat.vis_nocrlf|].
    constructor; [reflexivity|exact (NgxTomcat.Forall_nosep_nocrlf _ NgxTomcat.http11_nosep)]. }
  rewrite qser_split in Hh.
  destruct m0 as [|b m1]; [congruence|].
  assert (Hb : nosep b = true) by (inversion Hmn; assumption).
  destruct Hh as (x0 & c0 & x1' & HL & E & Hr & Hf).
  rewrite (NgxTomcat.lead_none _ _ _ _ HL b _ eq_refl Hb) in E.
  destruct (LlhttpReq.line_any _ _ _ _ Hline _ _ E) as [-> ->].
  destruct (grl_write (b :: m1) t0 m t ver Hm Hvis Hr) as (-> & -> & ->).
  destruct (go_fields_write0 fs0 _ fs x1 Hfs Hf) as [-> ->]. auto.
Qed.

(** Go reads a forwarded write exactly: the method, the target, the
    field section and the content, and stops at its end. *)
Theorem go_write w y r y' c :
  NgxTomcat.qw_ok_vis w -> GoReq (qw_bytes w ++ y) r y' c ->
  req_method r = qw_m w /\ req_target r = qw_t w /\ req_fields r = qw_fs w /\
  req_body r = qw_body w /\ y' = y.
Proof.
  intros Hw HX. pose proof Hw as ((Hx & _ & Hfr) & _).
  inversion HX as [x0 m t maj minor fs x1 body x'' cl Hh Hmaj Hb Hc | x0 fs x1 body Hh]; subst.
  - destruct (go_head_write w y m t (1, minor) fs x1 Hw Hh) as (-> & -> & Hv & -> & ->).
    injection Hv as ->.
    destruct (go_body_write _ _ _ _ y 1 body y' (le_n 1) Hx Hfr Hb) as [-> ->]. cbn. auto.
  - destruct (go_head_write w y _ _ (2, 0) fs x1 Hw Hh) as (_ & _ & Hv & _). discriminate Hv.
Qed.

(** ** The class of Go back ends *)

(** A back end that only takes what [GoReq] allows, and after a request
    goes on at the boundary or closes.  Go's server closes after a
    request whose content the handler left unread beyond 256 KiB
    (SV:1465), after an unanswered 100-continue (SV:1430), after CONNECT,
    on [Connection: close], and when keep-alives are off: all in it. *)
Definition go_be (be : backend) : Prop :=
  be [] = None /\
  forall x m t b r, be x = Some (m, t, b, r) ->
    exists rq r0 c, GoReq x rq r0 c /\
      req_method rq = m /\ req_target rq = t /\ req_body rq = b /\ (r = r0 \/ r = []).

Theorem go_faithful be : go_be be -> Expect.faithful_close_on NgxTomcat.qw_ok_vis be.
Proof.
  intros [Hn Hb]. split; [exact Hn|]. intros w y Hw.
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|] eqn:E; [|exact I].
  destruct (Hb _ _ _ _ _ E) as (rq & r0 & c & Hq & <- & <- & <- & Hr).
  destruct (go_write w y rq r0 c Hw Hq) as (-> & -> & _ & -> & ->). auto.
Qed.

(** ** Limits of the body reading, on every input *)

(** TR:655: on HTTP/1.1 a Transfer-Encoding that is not exactly one
    "chunked" is 501. *)
Theorem go_body_te_other minor fs x b x' :
  1 <= minor -> field_values s_transfer_encoding fs <> [] ->
  (forall v, field_values s_transfer_encoding fs = [v] -> lower v <> s_chunked) ->
  ~ GBody minor fs x b x'.
Proof.
  intros Hmin Hte Hv HB. inversion HB as [? v ? ? _ E Hl _ | ? ? ? ? Hg _ _ _ _ _ | ? Hg _]; subst.
  - exact (Hv v E Hl).
  - unfold te_go in Hg. destruct (field_values s_transfer_encoding fs); [congruence|].
    destruct minor; [lia|discriminate Hg].
  - unfold te_go in Hg. destruct (field_values s_transfer_encoding fs); [congruence|].
    destruct minor; [lia|discriminate Hg].
Qed.

(** The limits [docs/go-profile.md] lists, in the vocabulary of
    [Schema.Limit]: major version 1 (PRI * HTTP/2.0 aside), a coding
    other than exactly one "chunked", one Host, a Content-Length above
    2^63 - 1, more than 16 hex digits of chunk size, BWS before ";",
    1 MiB of header. *)
Definition go_limits : list Schema.Limit :=
  [Schema.LVersionMajor1; Schema.LTeNotChunked; Schema.LDupUnique; Schema.LClValue;
   Schema.LChunkSizeDigits; Schema.LChunkExtBws; Schema.LFieldSection].

(** ** Readings of concrete inputs *)

Definition crlf : bytes := [CR; LF].

Lemma go_head_build x c x1 m t v fs x2 :
  pline go_p PStart x = LOk c x1 -> c = m ++ SP :: t ++ SP :: v ->
  matches method_r m -> go_target t -> matches HTTP_version v ->
  XFields rfc_hdev go_p PFields x1 fs x2 ->
  GHead x (m, t, version_of v) fs x2.
Proof.
  intros E -> Hm Ht Hv HF.
  exists x, (m ++ SP :: t ++ SP :: v), x1. split; [apply XReqLine.XL_none|]. split; [exact E|].
  split; [apply GRL; assumption|].
  exact (xfields_fields _ _ _ _ _ HF None true [] eq_refl).
Qed.

Ltac go_line n r :=
  eapply (XF_line rfc_hdev go_p _ _ _ n r);
  [compute; reflexivity
  |cbn [name_ok rfc_hdev ignore_bad_names keep_bad_names orb]; XReqLine.mtch
  |unfold value_ok; XReqLine.mtch
  |].
Ltac go_end := apply XF_end; vm_compute; reflexivity.
Ltac go_tgt := split; [discriminate|vm_compute; reflexivity].

Definition s_HTTP10 : bytes := s2b "HTTP/1.0".

Lemma version11 : version_of s_HTTP11 = (1, 1). Proof. reflexivity. Qed.
Lemma version10 : version_of s_HTTP10 = (1, 0). Proof. reflexivity. Qed.

(** ** The deviations, each with a witness *)

(** G1: a target byte outside RFC 3986, visible ("[") or obs-text
    (0xFF).  url.ParseRequestURI refuses CTL only; no RFC profile accepts
    the request. *)
Definition w_d1 : bytes := s2b "GET /w[" ++ [xff] ++ s2b " HTTP/1.1" ++ crlf ++ s2b "Host: a" ++ crlf ++ crlf.

Theorem go_d1_witness :
  (exists r, GoReq w_d1 r [] true /\ req_target r = s2b "/w[" ++ [xff])
  /\ forall p r x' c, ~ Req p w_d1 r x' c.
Proof.
  split; [|apply (EnvoyReq.lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply GR_intro; [|reflexivity| |discriminate].
    + eapply (go_head_build w_d1 (s2b "GET /w[" ++ [xff] ++ s2b " HTTP/1.1") _ (s2b "GET") (s2b "/w[" ++ [xff]) s_HTTP11).
      * compute. reflexivity.
      * reflexivity.
      * XReqLine.mtch.
      * go_tgt.
      * XReqLine.mtch.
      * go_line (s2b "Host") (s2b " a"). go_end.
    + apply GB_none; vm_compute; reflexivity.
  - reflexivity.
Qed.

(** G2: a Host value that is not uri-host [":" port], made of
    [validHostByte] bytes ("a:b").  RFC 9112 §3.2 requires 400. *)
Definition w_d2 : bytes := NgxReq.req_of ["GET / HTTP/1.1"; "Host: a:b"] [].

Theorem go_d2_witness :
  (exists r, GoReq w_d2 r [] true /\ field_values s_host (req_fields r) = [s2b "a:b"])
  /\ forall p r x' c, ~ Req p w_d2 r x' c.
Proof.
  split; [|apply (EnvoyReq.lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply GR_intro; [|reflexivity| |discriminate].
    + eapply (go_head_build w_d2 (s2b "GET / HTTP/1.1") _ (s2b "GET") (s2b "/") s_HTTP11).
      * compute. reflexivity.
      * reflexivity.
      * XReqLine.mtch.
      * go_tgt.
      * XReqLine.mtch.
      * go_line (s2b "Host") (s2b " a:b"). go_end.
    + apply GB_none; vm_compute; reflexivity.
  - vm_compute. reflexivity.
Qed.

(** G3: a chunk-size followed by SP and nothing else ("3 "), which is
    not [chunk-ext]: CH:170 cuts trailing whitespace before parsing. *)
Definition w_d3 : bytes :=
  NgxReq.req_of ["POST /x HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "3 " ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ crlf).

Lemma gc_last0 x' : GChunked (s2b "0" ++ crlf ++ crlf ++ x') [] x'.
Proof.
  eapply (GC_last _ _ (s2b "0") []); [compute; reflexivity|XReqLine.mtch|left; reflexivity|].
  apply GT_end. vm_compute. reflexivity.
Qed.

Theorem go_d3_witness :
  (exists r, GoReq w_d3 r [] true /\ req_body r = s2b "abc")
  /\ forall p r x' c, ~ Req p w_d3 r x' c.
Proof.
  split; [|apply (EnvoyReq.lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply GR_intro; [|reflexivity| |discriminate].
    + eapply (go_head_build w_d3 (s2b "POST /x HTTP/1.1") _ (s2b "POST") (s2b "/x") s_HTTP11).
      * compute. reflexivity.
      * reflexivity.
      * XReqLine.mtch.
      * go_tgt.
      * XReqLine.mtch.
      * go_line (s2b "Host") (s2b " a"). go_line (s2b "Transfer-Encoding") (s2b " chunked"). go_end.
    + eapply (GB_chunked _ _ _ s_chunked); [vm_compute; lia|vm_compute; reflexivity|reflexivity|].
      change (s2b "abc") with (s2b "abc" ++ []).
      eapply (GC_chunk _ _ (s2b "3") [SP] (s2b "abc")).
      * compute. reflexivity.
      * XReqLine.mtch.
      * right. exists SP, []. split; [reflexivity|split; [reflexivity|constructor]].
      * vm_compute. lia.
      * reflexivity.
      * reflexivity.
      * apply gc_last0.
  - reflexivity.
Qed.

(** G4: Transfer-Encoding on HTTP/1.0 is ignored (TR:646).  With
    [Connection: keep-alive] Go reads a request with no content and stays
    on the connection: the next request starts at "0\r\n\r\n".  An RFC
    receiver that accepts reads the chunked content and stops at the end
    of the input. *)
Definition w_d4_rest : bytes := s2b "0" ++ crlf ++ crlf.
Definition w_d4 : bytes :=
  NgxReq.req_of ["POST /x HTTP/1.0"; "Host: a"; "Connection: keep-alive"; "Transfer-Encoding: chunked"]
    w_d4_rest.

Theorem go_d4_witness :
  (exists r, GoReq w_d4 r w_d4_rest false /\ req_body r = [])
  /\ (exists r c, spec lenient w_d4 = OAccept r [] c).
Proof.
  split; [|eexists; eexists; vm_compute; reflexivity].
  eexists. split.
  - eapply GR_intro; [|reflexivity| |].
    + eapply (go_head_build w_d4 (s2b "POST /x HTTP/1.0") _ (s2b "POST") (s2b "/x") s_HTTP10).
      * compute. reflexivity.
      * reflexivity.
      * XReqLine.mtch.
      * go_tgt.
      * XReqLine.mtch.
      * go_line (s2b "Host") (s2b " a"). go_line (s2b "Connection") (s2b " keep-alive").
        go_line (s2b "Transfer-Encoding") (s2b " chunked"). go_end.
    + apply GB_none; vm_compute; reflexivity.
    + intros _. split; vm_compute; reflexivity.
  - reflexivity.
Qed.

(** G5: Transfer-Encoding with Content-Length.  Go reads by chunked and
    keeps the connection; RFC 9112 §6.3 requires the server to close it
    after the response, so an RFC receiver that accepts never reads a
    second request from these bytes. *)
Definition w_d5_next : bytes := NgxReq.req_of ["GET /n HTTP/1.1"; "Host: a"] [].
Definition w_d5 : bytes :=
  NgxReq.req_of ["POST /x HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"; "Content-Length: 3"]
    (s2b "0" ++ crlf ++ crlf ++ w_d5_next).

Lemma fs_sim_fv_len nm fs fs' : fs_sim fs fs' ->
  (field_values nm fs = [] <-> field_values nm fs' = []).
Proof.
  induction 1 as [|[n v] [n' v'] fs fs' [Hn _] _ IH]; [tauto|].
  cbn [fst] in Hn. subst n'. unfold field_values in *. cbn [filter fst].
  destruct (bytes_eqb (lower n) nm); cbn [map]; [split; discriminate|exact IH].
Qed.

Lemma req_te_cl_closes p x r x' c :
  Req p x r x' c -> bytes_eqb (req_method r) s_CONNECT = false ->
  field_values s_transfer_encoding (req_fields r) <> [] ->
  field_values s_content_length (req_fields r) <> [] -> c = true.
Proof.
  intros H Hcn Hte Hcl. inversion H as [? m t maj minor fs x1 body tr ? forced ? _ _ _ _ _ Hb Hc]; subst.
  cbn [req_fields req_method] in Hcn, Hte, Hcl. unfold ReqBody in Hb. rewrite Hcn in Hb.
  destruct c; [reflexivity|]. destruct (Hc eq_refl) as [Hf _].
  revert Hf. inversion Hb; subst; intros Hf.
  - destruct (field_values s_content_length fs); [congruence|discriminate Hf].
  - congruence.
  - congruence.
Qed.

Theorem go_d5_witness :
  (exists r, GoReq w_d5 r w_d5_next false /\ req_body r = [])
  /\ (exists r c, spec lenient w_d5 = OAccept r w_d5_next c)
  /\ forall p r x' c, Req p w_d5 r x' c -> c = true.
Proof.
  split; [|split; [eexists; eexists; vm_compute; reflexivity|]].
  - eexists. split.
    + eapply GR_intro; [|reflexivity| |].
      * eapply (go_head_build w_d5 (s2b "POST /x HTTP/1.1") _ (s2b "POST") (s2b "/x") s_HTTP11).
        -- compute. reflexivity.
        -- reflexivity.
        -- XReqLine.mtch.
        -- go_tgt.
        -- XReqLine.mtch.
        -- go_line (s2b "Host") (s2b " a"). go_line (s2b "Transfer-Encoding") (s2b " chunked").
           go_line (s2b "Content-Length") (s2b " 3"). go_end.
      * eapply (GB_chunked _ _ _ s_chunked); [vm_compute; lia|vm_compute; reflexivity|reflexivity|].
        apply gc_last0.
      * intros _. split; vm_compute; reflexivity.
    + reflexivity.
  - intros p r x' c H.
    apply (Req_mono p lenient (profile_le_lenient p)) in H.
    destruct (spec_complete lenient _ _ _ _ H) as (r' & c' & E & S).
    vm_compute in E. injection E as <- _ _.
    destruct S as (Hm & _ & _ & Hf & _).
    apply (req_te_cl_closes lenient w_d5 r x' c H).
    + rewrite Hm. vm_compute. reflexivity.
    + intros E0. apply (fs_sim_fv_len _ _ _ Hf) in E0. vm_compute in E0. discriminate E0.
    + intros E0. apply (fs_sim_fv_len _ _ _ Hf) in E0. vm_compute in E0. discriminate E0.
Qed.

(** G6: bare CR before the request line (after a POST: SV:1045 discards
    up to four CR or LF bytes); no RFC profile reads a head there. *)
Theorem go_d6_witness :
  GHead NgxReqLine.w_lead (NgxReqLine.get_bytes, [x2f], (1, 1)) [] []
  /\ forall p rl fs x', ~ Head p NgxReqLine.w_lead rl fs x'.
Proof.
  split; [|exact (proj2 NgxReqLine.ngx_leading_crlf_needed)].
  exists ([x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] ++ [CR; LF; CR; LF]),
         [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31], [CR; LF].
  split; [|split; [vm_compute; reflexivity|split]].
  - apply XReqLine.XL_cr; [left; reflexivity|].
    eapply XReqLine.XL_empty; [reflexivity|vm_compute; reflexivity|apply XReqLine.XL_none].
  - change [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] with
      (NgxReqLine.get_bytes ++ SP :: [x2f] ++ SP :: [x48; x54; x54; x50; x2f; x31; x2e; x31]).
    change (1, 1) with (version_of [x48; x54; x54; x50; x2f; x31; x2e; x31]).
    apply GRL; [XReqLine.mtch|go_tgt|XReqLine.mtch].
  - assert (HX : XFields rfc_hdev go_p PFields [CR; LF] [] []) by (apply XF_end; reflexivity).
    exact (xfields_fields _ _ _ _ _ HX None true [] eq_refl).
Qed.

(** G7: a trailer line whose name is not a token ("A B: c").  TP:757
    canonicalMIMEHeaderKey takes names with SP, and the trailer section
    gets no second check (SV:1074 looks at the header section only). *)
Definition w_d7 : bytes :=
  NgxReq.req_of ["POST /x HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "0" ++ crlf ++ s2b "A B: c" ++ crlf ++ crlf).

Theorem go_d7_witness :
  (exists r, GoReq w_d7 r [] true /\ req_body r = [])
  /\ forall p r x' c, ~ Req p w_d7 r x' c.
Proof.
  split; [|apply (EnvoyReq.lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply GR_intro; [|reflexivity| |discriminate].
    + eapply (go_head_build w_d7 (s2b "POST /x HTTP/1.1") _ (s2b "POST") (s2b "/x") s_HTTP11).
      * compute. reflexivity.
      * reflexivity.
      * XReqLine.mtch.
      * go_tgt.
      * XReqLine.mtch.
      * go_line (s2b "Host") (s2b " a"). go_line (s2b "Transfer-Encoding") (s2b " chunked"). go_end.
    + eapply (GB_chunked _ _ _ s_chunked); [vm_compute; lia|vm_compute; reflexivity|reflexivity|].
      eapply (GC_last _ _ (s2b "0") []); [compute; reflexivity|XReqLine.mtch|left; reflexivity|].
      eapply (GT_line _ x41 (s2b " B: c")); [vm_compute; reflexivity|].
      apply GT_end. vm_compute. reflexivity.
  - reflexivity.
Qed.

(** G8: CONNECT with Content-Length.  Go frames the content like any
    other request (TR:499 has no CONNECT case) and takes "abc" as
    content; an RFC receiver gives CONNECT no content, and "abc" is the
    start of the tunnel. *)
Definition w_d8 : bytes :=
  NgxReq.req_of ["CONNECT a:443 HTTP/1.1"; "Host: a:443"; "Content-Length: 3"] (s2b "abc").

Theorem go_d8_witness :
  (exists r, GoReq w_d8 r [] true /\ req_body r = s2b "abc")
  /\ (exists r c, spec strict w_d8 = OAccept r (s2b "abc") c /\ req_body r = []).
Proof.
  split; [|eexists; eexists; split; vm_compute; reflexivity].
  eexists. split.
  - eapply GR_intro; [|reflexivity| |discriminate].
    + eapply (go_head_build w_d8 (s2b "CONNECT a:443 HTTP/1.1") _ (s2b "CONNECT") (s2b "a:443") s_HTTP11).
      * compute. reflexivity.
      * reflexivity.
      * XReqLine.mtch.
      * go_tgt.
      * XReqLine.mtch.
      * go_line (s2b "Host") (s2b " a:443"). go_line (s2b "Content-Length") (s2b " 3"). go_end.
    + apply (GB_length _ _ _ 3 (s2b "abc") []); try (vm_compute; reflexivity).
      * vm_compute. discriminate.
      * vm_compute. constructor; [XReqLine.mtch|constructor].
      * vm_compute. constructor; [reflexivity|constructor].
  - reflexivity.
Qed.

(** G9: asterisk-form with a method other than OPTIONS ("GET *"). *)
Definition w_d9 : bytes := NgxReq.req_of ["GET * HTTP/1.1"; "Host: a"] [].

Theorem go_d9_witness :
  (exists r, GoReq w_d9 r [] true /\ req_target r = [x2a])
  /\ forall p r x' c, ~ Req p w_d9 r x' c.
Proof.
  split; [|apply (EnvoyReq.lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply GR_intro; [|reflexivity| |discriminate].
    + eapply (go_head_build w_d9 (s2b "GET * HTTP/1.1") _ (s2b "GET") [x2a] s_HTTP11).
      * compute. reflexivity.
      * reflexivity.
      * XReqLine.mtch.
      * go_tgt.
      * XReqLine.mtch.
      * go_line (s2b "Host") (s2b " a"). go_end.
    + apply GB_none; vm_compute; reflexivity.
  - reflexivity.
Qed.
