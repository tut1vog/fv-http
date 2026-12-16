(** * Apache httpd 2.4.72 as an HTTP/1.1 receiver: the model and its theorems

    [ApacheProfile.v] is data: the RFC choice httpd's request reader makes
    at each decision point, and its values in the deviation vocabularies.
    This file turns that data into a reading relation and proves what the
    pair theorems need from it, as [EnvoyReq.v] does for Envoy.  There is
    no code-level model of httpd: the relation is built from the profile,
    read from source and checked against a compiled httpd 2.4.72
    ([docs/apache-profile.md]).  The theorems hold for httpd to the extent
    the profile describes it.

    The reading relation [ApReq] is [Spec.Req] for [apache_profile] with
    every deviation the documentation lists put in:

    - A1: the Transfer-Encoding elements before the final "chunked" are
      not checked (util.c [ap_is_chunked] looks at the end of the value
      only): [AB_chunked] asks only that the last element be chunked;
    - A2: a chunk extension is skipped unchecked, and SP/HTAB after the
      chunk size need no ";" ([apache_cdev], [ext_skip]): [AChunked];
    - A3: an HTTP/1.0 request framed by chunked does not force a close
      (no version check in [ap_read_request]): only Content-Length next
      to Transfer-Encoding forces it in [AB_chunked];
    - A4: HTTP/0.9 ("GET /" CRLF, [HttpProtocolOptions Allow0.9], the
      default): [AR_09];
    - A5: a major version other than 1 ("HTTP/2.0", "HTTP/9.5") is read as
      HTTP/1.1 ([ap_parse_request_line] only refuses major 0): [ApReq]
      asks [1 <= maj] and reads the request as version 1.1 ([ap_minor]);
    - A6: the target may be any visible ASCII ([TargetExtraBytes],
      [Schema.apache_reqline_dev] below), "?x" included;
    - there is no Host check ([host_ok] is gone): httpd checks Host
      against its own hostname syntax, which only rejects more.

    Every limit of [apache_limits] only rejects, so a receiver that has
    them is still in the class [apache_be].  The relation is wider than
    httpd, which is the safe direction for the pair theorems: whatever
    httpd reads, the relation reads.  One byte class is not in it: httpd
    also takes obs-text (bytes 0x80-0xFF) in a target, which
    [TargetExtraBytes] does not name; no writer in the pair theorems
    writes such a target (they are [qw_ok_vis]).

    Results:

    - [ap_fields_write], [ap_chunked_write]: httpd reads the field lines
      and chunks a forwarding intermediary writes as written.
    - [ap_write]: httpd reads a forwarded write whose target is visible
      ASCII ([NgxTomcat.qw_ok_vis]) exactly: method, target, field section
      and content, and stops at the boundary.
    - [apache_be], [apache_faithful]: the class of httpd back ends (any
      reader that only takes what [ApReq] allows, then goes on at the
      boundary or closes), and the faithfulness of every member.
    - the limits of the body reading, over every input: [ap_body_cl_dup]
      (two Content-Length pieces), [ap_body_te_semi] ("chunked;a=b"), and
      [ap_te_cl_closes] (Transfer-Encoding with Content-Length closes the
      connection).
    - the deviations, each with a witness: [ap_a1_witness] …
      [ap_a6_witness]. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Deviation H1Ser FwdSer ReqFwd Pair Ambiguity ReqFwdDev Downgrade.
From FvHttp Require XReqLine Schema ApacheProfile Expect NgxReqLine HapReqLine HapChunked
  LlhttpReq NgxTomcat NgxChunked NgxReq EnvoyReq DowngradeUnchecked.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The model *)

Definition ap_p : Profile := ApacheProfile.apache_profile.
Definition ap_rldev : XReqLine.RLDev := XReqLine.mkRLDev [] [TargetExtraBytes].
Definition ap_cdev : ChunkDev := ApacheProfile.apache_cdev.

(** The version httpd works with: a major version other than 1 is HTTP/1.1
    (A5). *)
Definition ap_minor (maj minor : nat) : nat := if maj =? 1 then minor else 1.

(** Chunked content: [Spec.Chunked] for [apache_profile] with the chunk
    extension skipped ([apache_cdev], A2).  The size bound (2^63 - 1, 413
    above it) is a limit and is left out. *)
Inductive AChunked : bytes -> bytes -> list field -> bytes -> Prop :=
| AC_last x x1 zs ext tr x' :
    line false (bare_cr_chunk ap_p) x = LOk (zs ++ ext) x1 ->
    matches zeros zs -> chunk_ext_ok ap_cdev ext ->
    Fields ap_p PTrailer None false x1 tr x' ->
    AChunked x [] tr x'
| AC_chunk x x1 hs ext d x2 data tr x' :
    line false (bare_cr_chunk ap_p) x = LOk (hs ++ ext) x1 ->
    matches chunk_size hs -> chunk_ext_ok ap_cdev ext ->
    0 < hex_value hs -> length d = hex_value hs ->
    x1 = d ++ CR :: LF :: x2 ->
    AChunked x2 data tr x' ->
    AChunked x (d ++ data) tr x'.

(** The body.  Chunked: the last element is "chunked" without parameters,
    nothing is asked of the others (A1); Content-Length next to it forces
    a close, the version does not (A3).  Content-Length: one decimal, one
    piece ([cl_duplicates] is false). *)
Inductive ABody (fs : list field) : bytes -> bytes -> bytes -> bool -> Prop :=
| AB_chunked x body tr x' :
    field_values s_transfer_encoding fs <> [] ->
    last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [] = s_chunked ->
    has_semi (last (list_elems (field_values s_transfer_encoding fs)) []) = false ->
    AChunked x body tr x' ->
    ABody fs x body x' (negb (is_nil_list (field_values s_content_length fs)))
| AB_length x n body x' :
    field_values s_transfer_encoding fs = [] ->
    cl_elems (field_values s_content_length fs) <> [] ->
    Forall (matches content_length) (cl_elems (field_values s_content_length fs)) ->
    Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs)) ->
    (1 < length (cl_pieces (field_values s_content_length fs)) -> cl_duplicates ap_p = true) ->
    x = body ++ x' -> length body = n ->
    ABody fs x body x' false
| AB_none x :
    field_values s_transfer_encoding fs = [] ->
    field_values s_content_length fs = [] ->
    ABody fs x [] x false.

(** CONNECT has no content here; httpd's CONNECT goes to mod_proxy_connect
    and is outside the pair theorems. *)
Definition AReqBody (m : bytes) (fs : list field) (x body x' : bytes) (forced : bool) : Prop :=
  if bytes_eqb m s_CONNECT then body = [] /\ x' = x /\ forced = false
  else ABody fs x body x' forced.

(** One request. *)
Inductive ApReq : bytes -> request -> bytes -> bool -> Prop :=
| AR_intro x m t maj minor fs x1 body x' forced close :
    XReqLine.XHead ap_rldev ap_p x (m, t, (maj, minor)) fs x1 ->
    1 <= maj ->
    XReqLine.xtarget_ok ap_rldev ap_p m t ->
    conn_noctl fs = true ->
    AReqBody m fs x1 body x' forced ->
    (close = false -> forced = false /\ persistent (ap_minor maj minor) fs = true) ->
    ApReq x (mkRequest m t (maj, minor) fs body []) x' close
| AR_09 x x0 m t x1 :
    XReqLine.XLead ap_rldev ap_p x x0 -> pline ap_p PStart x0 = LOk (m ++ SP :: t) x1 ->
    matches method_r m -> XReqLine.xtarget ap_rldev t -> XReqLine.xtarget_ok ap_rldev ap_p m t ->
    ApReq x (mkRequest m t (0, 9) [] [] []) x1 true.

(** ** Field lines as an intermediary writes them *)

Lemma ap_fvalue pos r : fvalue ap_p pos r = r.
Proof. destruct pos; reflexivity. Qed.

Lemma ap_ws_colon pos : ws_colon_at ap_p pos = false.
Proof. destruct pos; reflexivity. Qed.

Lemma ap_line pos c y : HapReqLine.all HapReqLine.nocrlf c ->
  forall c' y', pline ap_p pos (c ++ CR :: LF :: y) = LOk c' y' -> c' = c /\ y' = y.
Proof. intros H. apply LlhttpReq.line_any. exact H. Qed.

Lemma app_cons_nil {A} (a : list A) b c : a ++ b :: c <> [].
Proof. destruct a; discriminate. Qed.

(** A written field section is read as written, whatever line is still
    pending: the pending line is flushed by the first written line (or by
    the empty line), and each written line by the next one.  Written lines
    start with a name byte, so no obs-fold continuation is ever seen. *)
Theorem ap_fields_write pos : forall fs cur first z fs' z',
  forallb field_ok_ctl fs = true ->
  Fields ap_p pos cur first (flat_map ser_field fs ++ CRLF_b ++ z) fs' z' ->
  z' = z /\ exists o, flush ap_p pos cur = Some o /\ fs' = o ++ fs.
Proof.
  induction fs as [|[n v] fs IH]; intros cur first z fs' z' Hok HF.
  - cbn [flat_map app CRLF_b] in HF.
    change (CR :: LF :: z) with ([] ++ CR :: LF :: z) in HF.
    inversion HF as [cur0 first0 x x' o E Hfl | cur0 first0 x x1 n' r o fs0 x' E _ _ _
                    | cur0 first0 x x1 n' w r o fs0 x' Hw _ _ _ _ _ _
                    | x x1 b c fs0 x' Hc _ _ _ | first0 x x1 n' r b c k fs0 x' _ E _ _]; subst.
    + destruct (ap_line pos [] z (Forall_nil _) _ _ E) as [_ ->].
      split; [reflexivity|]. exists fs'. rewrite app_nil_r. auto.
    + destruct (ap_line pos [] z (Forall_nil _) _ _ E) as [Ec _]. exact (False_ind _ (app_cons_nil _ _ _ Ec)).
    + rewrite ap_ws_colon in Hw. discriminate Hw.
    + discriminate Hc.
    + destruct (ap_line pos [] z (Forall_nil _) _ _ E) as [Ec _]. discriminate Ec.
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hf Hfs].
    destruct (EnvoyReq.field_line_shape n v Hf) as (Hn & Hne & Hl & Hcr & Ht & Hnc).
    rewrite EnvoyReq.ser_cons in HF.
    set (rest := flat_map ser_field fs ++ CRLF_b ++ z) in HF.
    pose proof (fun b w => first_ok_sound _ _ b w EnvoyReq.name_first) as Hfirst.
    inversion HF as [cur0 first0 x x' o E Hfl | cur0 first0 x x1 n' r o fs0 x' E Hn' Hfl HF'
                    | cur0 first0 x x1 n' w r o fs0 x' Hw _ _ _ _ _ _
                    | x x1 b c fs0 x' Hc _ _ _ | first0 x x1 n' r b c k fs0 x' _ E Hb _]; subst.
    + destruct (ap_line pos _ _ Hl _ _ E) as [Ec _]. exact (False_ind _ (app_cons_nil _ _ _ (eq_sym Ec))).
    + destruct (ap_line pos _ _ Hl _ _ E) as [Ec ->].
      destruct (first_sep EnvoyReq.is_colon n' n COLON COLON r v
                  (EnvoyReq.no_colon _ (alpha_ok_sound _ _ _ EnvoyReq.name_not_colon Hn'))
                  (EnvoyReq.no_colon _ Hnc) eq_refl eq_refl Ec) as (-> & _ & ->).
      destruct (IH _ _ _ _ _ Hfs HF') as (-> & o' & Ho' & ->).
      apply DowngradeUnchecked.flush_some_inv in Ho'. subst o'.
      rewrite ap_fvalue, Ht. split; [reflexivity|]. exists o. auto.
    + rewrite ap_ws_colon in Hw. discriminate Hw.
    + discriminate Hc.
    + exfalso. destruct (ap_line pos _ _ Hl _ _ E) as [Ec _].
      destruct n as [|a n]; [congruence|]. injection Ec as -> _.
      specialize (Hfirst a n Hn). unfold EnvoyReq.not_spht in Hfirst. rewrite Hb in Hfirst. discriminate Hfirst.
Qed.

(** ** Chunks as an intermediary writes them *)

Lemma ap_ext_hdnh ext : chunk_ext_ok ap_cdev ext -> LlhttpReq.hdnh ext.
Proof.
  unfold chunk_ext_ok. cbn [ext_skip ap_cdev ApacheProfile.apache_cdev].
  intros [->|(b & r & -> & Hb & _)]; [exact I|exact (EnvoyReq.ext_not_hex b Hb)].
Qed.

Lemma ap_chunk_line_write hs0 hs ext : NgxChunked.all_hex hs0 -> matches chunk_size hs ->
  chunk_ext_ok ap_cdev ext -> hs ++ ext = hs0 -> hs = hs0 /\ ext = [].
Proof.
  intros H0 Hs He E. destruct (HapChunked.hex_of_size hs Hs) as [_ Hh].
  destruct (LlhttpReq.hex_split hs ext hs0 [] Hh H0 (ap_ext_hdnh ext He) I) as [-> ->];
    [rewrite app_nil_r; exact E|]. auto.
Qed.

(** A2 does not fire on written chunks: httpd reads the content as
    written and stops after the trailer section. *)
Theorem ap_chunked_write hx cs tr : hx_ok hx -> forallb field_ok_ctl tr = true ->
  forall y d tr' y', AChunked (chunk_enc hx cs tr ++ y) d tr' y' -> d = concat cs /\ y' = y.
Proof.
  intros Hx Htr. induction cs as [|d0 cs IH]; intros y d tr' y' HC.
  - unfold chunk_enc in HC. cbn [flat_map app CRLF_b] in HC.
    change (x30 :: CR :: LF :: (flat_map ser_field tr ++ [CR; LF]) ++ y)
      with ([x30] ++ CR :: LF :: (flat_map ser_field tr ++ CRLF_b ++ y)) in HC.
    + rewrite <- app_assoc in HC.
      inversion HC as [x x1 zs ext tr0 x' E Hz He HT | x x1 hs ext d' x2 data tr0 x' E Hs He Hp _ _ _]; subst.
      * destruct (LlhttpReq.line_any _ _ _ _ (Forall_cons _ (eq_refl : HapReqLine.nocrlf x30 = true) (Forall_nil _)) _ _ E) as [_ ->].
        destruct (ap_fields_write PTrailer tr None false y tr' y' Htr HT) as [-> _]. auto.
      * destruct (LlhttpReq.line_any _ _ _ _ (Forall_cons _ (eq_refl : HapReqLine.nocrlf x30 = true) (Forall_nil _)) _ _ E) as [Ec _].
        destruct (ap_chunk_line_write [x30] hs ext (Forall_cons x30 (eq_refl : is_hexdig x30 = true) (Forall_nil _)) Hs He Ec) as [-> _].
        vm_compute in Hp. lia.
  - destruct d0 as [|b0 d0'].
    + unfold chunk_enc in HC. cbn [flat_map chunk1 app] in HC. destruct (IH y d tr' y' HC) as [-> ->]. auto.
    + destruct (Hx (length (b0 :: d0')) ltac:(cbn; lia)) as [Hsz Hval].
      destruct (HapChunked.hex_of_size _ Hsz) as [_ Hh].
      assert (Ein : chunk_enc hx ((b0 :: d0') :: cs) tr ++ y =
                    hx (length (b0 :: d0')) ++ CR :: LF :: ((b0 :: d0') ++ CR :: LF :: (chunk_enc hx cs tr ++ y))).
      { unfold chunk_enc. cbn [flat_map]. unfold chunk1, CRLF_b.
        rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. }
      pose proof (eq_rect _ (fun z => AChunked z d tr' y') HC _ Ein) as HC2. clear HC. rename HC2 into HC.
      inversion HC as [x x1 zs ext tr0 x' E Hz He HT | x x1 hs ext d' x2 data tr0 x' E Hs He Hp Hl E1 HC']; subst.
      * destruct (LlhttpReq.line_any _ _ _ _ (EnvoyReq.all_hex_nocrlf _ Hh) _ _ E) as [Ec _].
        destruct (ap_chunk_line_write _ zs ext Hh (HapChunked.zeros_size zs Hz) He Ec) as [Ez _].
        rewrite <- Ez, (HapChunked.zeros_value zs Hz) in Hval. cbn in Hval. lia.
      * destruct (LlhttpReq.line_any _ _ _ _ (EnvoyReq.all_hex_nocrlf _ Hh) _ _ E) as [Ec E1'].
        destruct (ap_chunk_line_write _ hs ext Hh Hs He Ec) as [Ehs _].
        rewrite Ehs, Hval in Hl.
        destruct (EnvoyReq.app_same_len (b0 :: d0') (CR :: LF :: (chunk_enc hx cs tr ++ y)) d' (CR :: LF :: x2) (eq_sym E1') (eq_sym Hl))
          as [<- E2].
        injection E2 as <-.
        destruct (IH y data tr' y' HC') as [-> ->]. auto.
Qed.

(** ** A whole forwarded request *)

Lemma ap_only_rx : NgxTomcat.only_rx ap_rldev.
Proof. intros d [<-|[]]. right. reflexivity. Qed.

Lemma ap_body_write hx fs fr body y body' y' forced :
  hx_ok hx -> qfr_ok fs fr body ->
  ABody fs (qpayload hx fr body ++ y) body' y' forced -> body' = body /\ y' = y.
Proof.
  intros Hx Hfr HB. destruct fr as [|cs tr]; cbn [qpayload] in HB.
  - destruct Hfr as [Hte Hcl]. unfold cl_ok in Hcl.
    inversion HB as [x b tr' x' Hte' _ _ _ | x n b x' _ Hne _ Hn _ Ex Hl | x _ Hcl0]; subst.
    + congruence.
    + destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
      * exfalso. apply Hne. reflexivity.
      * apply andb_true_iff in Hcl as [Hc Hn']. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn'.
        rewrite (cl_elems_single v Hc) in Hn. inversion Hn as [|? ? Hv _]; subst.
        destruct (EnvoyReq.app_same_len body y body' y' Ex ltac:(lia)) as [-> ->]. auto.
    + rewrite Hcl0 in Hcl. apply is_nil_true in Hcl. subst body. auto.
  - destruct Hfr as (Hte & Hcl & Hcs & Htr).
    inversion HB as [x b tr' x' _ _ _ HC | x n b x' Hte' _ _ _ _ _ _ | x Hte' _]; subst.
    + destruct (ap_chunked_write hx cs tr Hx (forallb_ctl_wider tr Htr) y body' tr' y' HC) as [-> ->]. auto.
    + rewrite Hte in Hte'. discriminate Hte'.
    + rewrite Hte in Hte'. discriminate Hte'.
Qed.

(** httpd reads a forwarded write exactly: the method, the target, the
    field section and the content, and stops at its end.  A1 and A3 only
    accept more or keep the connection; A2 needs chunk lines a writer does
    not write; the HTTP/0.9 reading (A4) needs a line with no version. *)
Theorem ap_write w y r y' c :
  NgxTomcat.qw_ok_vis w -> ApReq (qw_bytes w ++ y) r y' c ->
  req_method r = qw_m w /\ req_target r = qw_t w /\ req_fields r = qw_fs w /\
  req_body r = qw_body w /\ y' = y.
Proof.
  intros ((Hx & Hok & Hfr) & Hvis) HX.
  destruct w as [hx m t fs fr body]. unfold qw_bytes in *. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  pose proof (NgxTomcat.qser_ok_dev_nonempty m t fs Hok) as Hne.
  assert (Hm : matches method_r m).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. apply matchb_spec. tauto. }
  assert (Hcn : bytes_eqb m s_CONNECT = false).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. apply negb_true_iff. tauto. }
  assert (Hfs : forallb field_ok_ctl fs = true).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. tauto. }
  destruct (method_nosep m Hm) as [Hmne Hmn].
  pose proof (NgxTomcat.vis_Forall t Hvis) as Htv.
  assert (Hline : HapReqLine.all HapReqLine.nocrlf (m ++ SP :: t ++ SP :: s_HTTP11)).
  { unfold HapReqLine.all. apply Forall_app. split; [exact (NgxTomcat.Forall_nosep_nocrlf _ Hmn)|].
    constructor; [reflexivity|]. apply Forall_app.
    split; [eapply Forall_impl; [|exact Htv]; exact NgxTomcat.vis_nocrlf|].
    constructor; [reflexivity|exact (NgxTomcat.Forall_nosep_nocrlf _ NgxTomcat.http11_nosep)]. }
  rewrite qser_split in HX.
  destruct m as [|b m0]; [congruence|].
  assert (Hb : nosep b = true) by (inversion Hmn; assumption).
  inversion HX as [x0 m' t' maj minor fs' x1 body' x'' forced cl Hh Hmaj Ht' Hco Hbd Hc
                  |x0 x00 m' t' x1 HL E Hm' Ht' Htok]; subst.
  - destruct Hh as (x0 & c0 & x1' & HL & E & Hr & Hf).
    rewrite (NgxTomcat.lead_none _ _ _ _ HL b _ eq_refl Hb) in E.
    destruct (LlhttpReq.line_any _ _ _ _ Hline _ _ E) as [-> ->].
    destruct (NgxTomcat.xrl_write ap_rldev ap_p (b :: m0) t m' t' (maj, minor) ap_only_rx Hm Hne Hvis Hr)
      as (-> & -> & _).
    destruct (ap_fields_write PFields fs None true _ fs' x1 Hfs Hf) as (-> & o & Ho & ->).
    cbn in Ho. injection Ho as <-. cbn [app] in *.
    unfold AReqBody in Hbd. rewrite Hcn in Hbd.
    destruct (ap_body_write hx fs fr body y _ _ _ Hx Hfr Hbd) as [-> ->].
    cbn. auto.
  - exfalso.
    rewrite (NgxTomcat.lead_none _ _ _ _ HL b _ eq_refl Hb) in E.
    destruct (LlhttpReq.line_any _ _ _ _ Hline _ _ E) as [Ec _].
    destruct (first_sep is_lenient_ws m' (b :: m0) SP SP t' (t ++ SP :: s_HTTP11)
                (NgxTomcat.method_nonws m' Hm') (NgxTomcat.method_nonws _ Hm) NgxTomcat.sp_lws NgxTomcat.sp_lws Ec)
      as (_ & _ & ->).
    pose proof (NgxTomcat.xtarget_nonws ap_rldev _ ap_only_rx Ht') as Hn.
    apply Forall_app in Hn as [_ Hn]. inversion Hn. discriminate.
Qed.

(** ** The class of httpd back ends *)

(** A back end that only takes what [ApReq] allows, and after a request
    goes on at the boundary or closes.  httpd discards an unread body at
    the end of each request ([ap_finalize_request_protocol] calls
    [ap_discard_request_body]) or closes when it cannot
    ([ap_status_drops_connection], or [expecting_100] with no 100 sent:
    [ap_set_keepalive]); the limits of [apache_limits], [Connection:
    close] and [MaxKeepAliveRequests] are all in it. *)
Definition apache_be (be : backend) : Prop :=
  be [] = None /\
  forall x m t b r, be x = Some (m, t, b, r) ->
    exists rq r0 c, ApReq x rq r0 c /\
      req_method rq = m /\ req_target rq = t /\ req_body rq = b /\ (r = r0 \/ r = []).

Lemma apache_be_close (close : bytes -> bytes -> bool) be : apache_be be ->
  apache_be (fun x => match be x with
                      | Some (m, t, b, r) => if close m t then Some (m, t, b, []) else Some (m, t, b, r)
                      | None => None
                      end).
Proof.
  intros [Hn Hb]. split; [rewrite Hn; reflexivity|].
  intros x m t b r. destruct (be x) as [[[[m0 t0] b0] r0]|] eqn:E; [|discriminate].
  destruct (Hb _ _ _ _ _ E) as (rq & r1 & c & Hq & Hm & Ht & Hbd & Hr).
  destruct (close m0 t0); intros H; injection H as <- <- <- <-;
    exists rq, r1, c; repeat split; auto; destruct Hr; auto.
Qed.

Theorem apache_faithful be : apache_be be -> Expect.faithful_close_on NgxTomcat.qw_ok_vis be.
Proof.
  intros [Hn Hb]. split; [exact Hn|]. intros w y Hw.
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|] eqn:E; [|exact I].
  destruct (Hb _ _ _ _ _ E) as (rq & r0 & c & Hq & <- & <- & <- & Hr).
  destruct (ap_write w y rq r0 c Hw Hq) as (-> & -> & _ & -> & ->). auto.
Qed.

(** ** Limits of the body reading, on every input *)

(** Two Content-Length pieces, equal or not: merged by apr_table_compress
    into "3, 3", which ap_parse_strict_length refuses (400). *)
Theorem ap_body_cl_dup fs x b x' f :
  1 < length (cl_pieces (field_values s_content_length fs)) ->
  field_values s_transfer_encoding fs = [] -> ~ ABody fs x b x' f.
Proof.
  intros Hn Hte HB. inversion HB as [? ? ? ? Hte' _ _ _ | ? ? ? ? _ _ _ _ Hd _ _ | ? _ Hcl]; subst.
  - exact (Hte' Hte).
  - discriminate (Hd Hn).
  - rewrite Hcl in Hn. cbn in Hn. lia.
Qed.

(** "chunked" with parameters is not chunked to [ap_is_chunked]: 400. *)
Theorem ap_body_te_semi fs x b x' f :
  field_values s_transfer_encoding fs <> [] ->
  has_semi (last (list_elems (field_values s_transfer_encoding fs)) []) = true ->
  ~ ABody fs x b x' f.
Proof.
  intros Hte Hs HB. inversion HB as [? ? ? ? _ _ Hs' _ | ? ? ? ? Hte' _ _ _ _ _ _ | ? Hte' _]; subst.
  - congruence.
  - exact (Hte Hte').
  - exact (Hte Hte').
Qed.

(** Transfer-Encoding with Content-Length: httpd drops Content-Length,
    reads chunked, and closes the connection afterwards (protocol.c,
    [conn->keepalive = AP_CONN_CLOSE]). *)
Theorem ap_te_cl_closes x r x' c :
  ApReq x r x' c -> field_values s_transfer_encoding (req_fields r) <> [] ->
  field_values s_content_length (req_fields r) <> [] -> bytes_eqb (req_method r) s_CONNECT = false ->
  c = true.
Proof.
  intros H Hte Hcl Hcn. inversion H as [x0 m t maj minor fs x1 body x'' forced close Hh _ _ _ Hb Hc | ]; subst.
  - cbn [req_fields req_method] in Hte, Hcl, Hcn. unfold AReqBody in Hb. rewrite Hcn in Hb.
    destruct c; [reflexivity|]. destruct (Hc eq_refl) as [Hf _].
    inversion Hb as [? ? ? ? _ _ _ _ | ? ? ? ? Hte' _ _ _ _ _ _ | ? Hte' _]; subst.
    + destruct (field_values s_content_length fs) eqn:Ecl; [exfalso; apply Hcl; reflexivity|discriminate Hf].
    + congruence.
    + congruence.
  - reflexivity.
Qed.

(** ** Readings of concrete inputs *)

Lemma ap_req_build x c x1 m t v maj minor fs x2 body x' forced :
  pline ap_p PStart x = LOk c x1 -> c = m ++ SP :: t ++ SP :: v ->
  matches method_r m -> XReqLine.xtarget ap_rldev t -> XReqLine.xversion ap_rldev v (maj, minor) ->
  1 <= maj -> Fields ap_p PFields None true x1 fs x2 ->
  XReqLine.xtarget_ok ap_rldev ap_p m t -> conn_noctl fs = true ->
  AReqBody m fs x2 body x' forced ->
  (forced = false /\ persistent (ap_minor maj minor) fs = true) ->
  ApReq x (mkRequest m t (maj, minor) fs body []) x' false.
Proof.
  intros E -> Hm Ht Hv Hmaj HF Htg Hc Hb Hp.
  eapply AR_intro; [|exact Hmaj|exact Htg|exact Hc|exact Hb|intros _; exact Hp].
  exists x, (m ++ SP :: t ++ SP :: v), x1. split; [apply XReqLine.XL_none|]. split; [exact E|].
  split; [|exact HF]. apply XReqLine.XRL_dev; assumption.
Qed.

Lemma areq_nc m fs x body x' forced : bytes_eqb m s_CONNECT = false ->
  ABody fs x body x' forced -> AReqBody m fs x body x' forced.
Proof. intros H Hb. unfold AReqBody. rewrite H. exact Hb. Qed.

Ltac f_line n r :=
  eapply (F_field ap_p PFields _ _ _ _ n r);
  [compute; reflexivity | XReqLine.mtch | compute; reflexivity |].
Lemma fields_conv p pos cur first x fs fs' x' :
  Fields p pos cur first x fs' x' -> fs' = fs -> Fields p pos cur first x fs x'.
Proof. intros H ->. exact H. Qed.

Ltac f_end := eapply F_end; [compute; reflexivity | compute; reflexivity].
Ltac rl_parts := [> compute; reflexivity | reflexivity | XReqLine.mtch | left; XReqLine.mtch
                  | left; split; [XReqLine.mtch|reflexivity] | lia | ..].

Definition crlf : bytes := [CR; LF].

(** ** The deviations, each with a witness *)

(** A1: "Transfer-Encoding: @@, chunked".  httpd reads the content "abc"
    (as a server; mod_proxy_http in front refuses it with 500, see
    [ApachePair]); "@@" is not a transfer-coding, so no RFC profile
    accepts the message. *)
Definition w_a1 : bytes :=
  NgxReq.req_of ["POST /x HTTP/1.1"; "Host: a"; "Transfer-Encoding: @@, chunked"]
    (s2b "3" ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ crlf).

Lemma ac_abc_rest y : AChunked (s2b "3" ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ crlf ++ y) (s2b "abc") [] y.
Proof.
  eapply (AC_chunk _ _ (s2b "3") [] (s2b "abc")).
  - compute. reflexivity.
  - XReqLine.mtch.
  - left. reflexivity.
  - vm_compute. lia.
  - reflexivity.
  - reflexivity.
  - eapply (AC_last _ _ (s2b "0") []); [compute; reflexivity|XReqLine.mtch|left; reflexivity|].
    eapply F_end; [|reflexivity].
    exact (DowngradeUnchecked.pline_clean ap_p PTrailer [] y eq_refl).
Qed.

Lemma lenient_rejects x s : spec lenient x = OReject s -> forall p r x' c, ~ Req p x r x' c.
Proof. exact (EnvoyReq.lenient_rejects x s). Qed.

Theorem ap_a1_witness :
  (exists r, ApReq w_a1 r [] false /\ req_body r = s2b "abc")
  /\ forall p r x' c, ~ Req p w_a1 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply (ap_req_build w_a1 (s2b "POST /x HTTP/1.1") _ (s2b "POST") (s2b "/x") (s2b "HTTP/1.1") 1 1);
      rl_parts.
    + f_line (s2b "Host") (s2b " a"). f_line (s2b "Transfer-Encoding") (s2b " @@, chunked"). f_end.
    + left. vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + apply areq_nc; [vm_compute; reflexivity|].
      replace false with (negb (is_nil_list (field_values s_content_length
        [(s2b "Host", s2b "a"); (s2b "Transfer-Encoding", s2b "@@, chunked")]))) by reflexivity.
      apply AB_chunked with (tr := []); [vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|].
      pose proof (ac_abc_rest []) as H. rewrite app_nil_r in H. exact H.
    + split; reflexivity.
  - reflexivity.
Qed.

(** A2: a chunk size followed by SP and nothing else ("3 "); no RFC
    profile accepts the message. *)
Definition w_a2 : bytes :=
  NgxReq.req_of ["POST /x HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "3 " ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ crlf).

Theorem ap_a2_witness :
  (exists r, ApReq w_a2 r [] false /\ req_body r = s2b "abc")
  /\ forall p r x' c, ~ Req p w_a2 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply (ap_req_build w_a2 (s2b "POST /x HTTP/1.1") _ (s2b "POST") (s2b "/x") (s2b "HTTP/1.1") 1 1);
      rl_parts.
    + f_line (s2b "Host") (s2b " a"). f_line (s2b "Transfer-Encoding") (s2b " chunked"). f_end.
    + left. vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + apply areq_nc; [vm_compute; reflexivity|].
      replace false with (negb (is_nil_list (field_values s_content_length
        [(s2b "Host", s2b "a"); (s2b "Transfer-Encoding", s2b "chunked")]))) by reflexivity.
      apply AB_chunked with (tr := []); [vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|].
      eapply (AC_chunk _ _ (s2b "3") [SP] (s2b "abc")).
      * compute. reflexivity.
      * XReqLine.mtch.
      * right. exists SP, []. split; [reflexivity|split; [reflexivity|constructor]].
      * vm_compute. lia.
      * reflexivity.
      * reflexivity.
      * eapply (AC_last _ _ (s2b "0") []); [compute; reflexivity|XReqLine.mtch|left; reflexivity|].
        eapply F_end; [|reflexivity]. vm_compute. reflexivity.
    + split; reflexivity.
  - reflexivity.
Qed.

(** A3: an HTTP/1.0 request framed by chunked, with "Connection:
    keep-alive".  httpd reads it and keeps the connection (tested: a
    second request on it is answered); RFC 9112 §6.1 makes every RFC
    profile close after it (or reject it). *)
Definition w_a3 : bytes :=
  NgxReq.req_of ["POST /x HTTP/1.0"; "Connection: keep-alive"; "Transfer-Encoding: chunked"]
    (s2b "3" ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ crlf).

Definition fs_a3 : list field :=
  [(s2b "Connection", s2b "keep-alive"); (s2b "Transfer-Encoding", s2b "chunked")].

Theorem ap_a3_witness :
  ApReq w_a3 (mkRequest (s2b "POST") (s2b "/x") (1, 0) fs_a3 (s2b "abc") []) [] false
  /\ forall p r x' c, Req p w_a3 r x' c -> c = true.
Proof.
  split.
  - eapply (ap_req_build w_a3 (s2b "POST /x HTTP/1.0") _ (s2b "POST") (s2b "/x") (s2b "HTTP/1.0") 1 0);
      rl_parts.
    + eapply fields_conv; [f_line (s2b "Connection") (s2b " keep-alive");
        f_line (s2b "Transfer-Encoding") (s2b " chunked"); f_end | vm_compute; reflexivity].
    + left. vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + apply areq_nc; [vm_compute; reflexivity|].
      replace false with (negb (is_nil_list (field_values s_content_length fs_a3))) by reflexivity.
      apply AB_chunked with (tr := []); [vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|].
      pose proof (ac_abc_rest []) as H. rewrite app_nil_r in H. exact H.
    + split; reflexivity.
  - intros p r x' c HR.
    pose proof (Req_mono p lenient (profile_le_lenient p) _ _ _ _ HR) as HL.
    destruct (spec_complete _ _ _ _ _ HL) as (r' & c' & E & S). vm_compute in E.
    injection E as <- <- _.
    destruct c; [reflexivity|exfalso].
    inversion HR as [x0 m t maj minor fs x1 body tr x'' forced close Hh Hmaj Ht Hho Hco Hb Hc]; subst.
    destruct S as (Sm & _ & Sv & Sf & _). cbn in Sm, Sv, Sf. injection Sv as ->.
    destruct (Hc eq_refl) as [Hf _].
    unfold ReqBody in Hb. rewrite Sm in Hb. cbn in Hb.
    pose proof (field_values_sim s_transfer_encoding _ _ Sf) as Ete. cbn in Ete.
    rewrite Hf in Hb. inversion Hb; subst;
      try (match goal with
           | H : _ || _ = false |- _ => rewrite ?Nat.eqb_refl, orb_true_r in H; discriminate H
           | H : false = _ || _ |- _ => rewrite ?Nat.eqb_refl, orb_true_r in H; discriminate H
           end);
      match goal with H : field_values s_transfer_encoding fs = [] |- _ =>
        rewrite H in Ete; discriminate Ete end.
Qed.

(** A4: HTTP/0.9.  "GET /" CRLF is a whole request; the connection closes
    after the answer.  No RFC profile reads a request there. *)
Definition w_a4 : bytes := s2b "GET /" ++ crlf.

Theorem ap_a4_witness :
  ApReq w_a4 (mkRequest (s2b "GET") (s2b "/") (0, 9) [] [] []) [] true
  /\ forall p r x' c, ~ Req p w_a4 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 400); vm_compute; reflexivity].
  eapply (AR_09 w_a4 w_a4); [apply XReqLine.XL_none|compute; reflexivity|XReqLine.mtch| |].
  - left. XReqLine.mtch.
  - left. vm_compute. reflexivity.
Qed.

(** A5: "HTTP/2.0" on an HTTP/1.1 connection is read as HTTP/1.1 (and the
    connection persists); RFC 9112 §2.3 asks for major version 1, so no
    RFC profile reads a request there. *)
Definition w_a5 : bytes := NgxReq.req_of ["GET / HTTP/2.0"; "Host: a"] [].

Theorem ap_a5_witness :
  ApReq w_a5 (mkRequest (s2b "GET") (s2b "/") (2, 0) [(s2b "Host", s2b "a")] [] []) [] false
  /\ forall p r x' c, ~ Req p w_a5 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 505); vm_compute; reflexivity].
  eapply (ap_req_build w_a5 (s2b "GET / HTTP/2.0") _ (s2b "GET") (s2b "/") (s2b "HTTP/2.0") 2 0);
    [compute; reflexivity|reflexivity|XReqLine.mtch|left; XReqLine.mtch
    |left; split; [XReqLine.mtch|reflexivity]|lia| | | | |].
  - eapply fields_conv; [f_line (s2b "Host") (s2b " a"); f_end | vm_compute; reflexivity].
  - left. vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - apply areq_nc; [vm_compute; reflexivity|]. apply AB_none; vm_compute; reflexivity.
  - split; reflexivity.
Qed.

(** A6: a target byte outside RFC 3986 ("/w[", which httpd forwards as
    "/w%5B"); no RFC profile accepts it. *)
Definition w_a6 : bytes := NgxReq.req_of ["GET /w[ HTTP/1.1"; "Host: a"] [].

Theorem ap_a6_witness :
  (exists r, ApReq w_a6 r [] false /\ req_target r = s2b "/w[")
  /\ forall p r x' c, ~ Req p w_a6 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply (ap_req_build w_a6 (s2b "GET /w[ HTTP/1.1") _ (s2b "GET") (s2b "/w[") (s2b "HTTP/1.1") 1 1).
    + compute. reflexivity.
    + reflexivity.
    + XReqLine.mtch.
    + right. split; [left; reflexivity|split; [discriminate|reflexivity]].
    + left. split; [XReqLine.mtch|reflexivity].
    + lia.
    + f_line (s2b "Host") (s2b " a"). f_end.
    + right. right. split; [left; reflexivity|split; vm_compute; reflexivity].
    + vm_compute. reflexivity.
    + apply areq_nc; [vm_compute; reflexivity|]. apply AB_none; vm_compute; reflexivity.
    + split; reflexivity.
  - reflexivity.
Qed.

(** ** Schema entries *)

(** httpd, default configuration ([docs/apache-profile.md], limit table):
    excess or non-SP whitespace in the request line, a fragment, userinfo
    or non-http scheme in the target, Host syntax (empty Host, two Host
    lines), an Expect other than 100-continue, two Content-Length lines,
    a Content-Length or chunk-size above 2^63 - 1, an empty
    Transfer-Encoding element after "chunked", more than ten SP/HTAB
    after the chunk size, 8190-byte lines, 100 fields. *)
Definition apache_limits : list Schema.Limit :=
  [Schema.LReqLineWs; Schema.LTargetBytes; Schema.LHostSyntax; Schema.LExpect; Schema.LDupUnique;
   Schema.LClValue; Schema.LChunkSizeValue; Schema.LTeEmptyElem; Schema.LChunkExtBws;
   Schema.LFieldSection; Schema.LFieldCount].

Definition apache_lead_dev : list LeadDev := [].
Definition apache_reqline_dev : list ReqLineDev := [TargetExtraBytes; Http09].

(** Each request-line entry has its witness in this model. *)
Theorem apache_reqline_dev_witnessed :
  forall d, In d apache_reqline_dev ->
    (d = TargetExtraBytes /\ ltac:(let t := type of ap_a6_witness in exact t))
    \/ (d = Http09 /\ ltac:(let t := type of ap_a4_witness in exact t)).
Proof.
  intros d [<-|[<-|[]]]; [left|right]; split; try reflexivity.
  - exact ap_a6_witness.
  - exact ap_a4_witness.
Qed.
