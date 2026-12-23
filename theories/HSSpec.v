(** * HS21-HS30 (file HSSpec): the RFC specification sender and recipient,
    and H1-v3

    HS-II-A proved NO on the sender relation [HSSend.RfcSends] with the
    recipient side given by [Spec.Allowed].  The two open obligations it
    left are coverage, not more proof power: is every RFC-compliant sender
    inside [RfcSends] (HS-O1c), and does every RFC-compliant recipient keep
    the request boundary (HS-O2)?  Both are statements about objects
    described *independently* of the HS-II-A ones, so this file introduces
    two such descriptions and relates them.

    - [SpecSends] (HS24): a specification sender described on bytes.  A
      message is a sequence of CRLF-terminated lines - a request-line and
      field lines, each one a byte string in the grammar of RFC 9112 §3 and
      §5.1 - then an empty line, then body bytes framed by RFC 9112 §6.3.
      Nothing here is a structured record: field lines are byte strings,
      not (name, value) pairs, and the chunked body is an inductive
      relation on bytes ([CBody], RFC 9112 §7.1), not a list of chunks.
    - [spec_sends_covered] (HS25): every [SpecSends] message is the bytes of
      an [RfcSends] write, so HS-O1c holds for this description of the
      sender: S_RFC (as described here) is inside S_HS.  The proof splits
      each field line at its first colon ([field_line_split],
      [decode_line_split]) and turns a [CBody] derivation into a chunk list
      ([cbody_chunks]).
    - [RfcReads], [FramedAccept], [RfcFramesOn] (HS26): the recipient
      obligations of RFC 9112 taken directly from the text and *not* from
      [Allowed]: on an accept, the input splits as head, empty line, body,
      remainder; the head lines are non-empty and LF-free (§2.2: a line ends
      at the first LF, and the header section ends at the first empty line);
      the request's fields are the decoded head lines (§5.1); and the body
      bytes are those §6.3 prescribes for those fields ([BodyBytes]).
      [RfcFramesOn P] is the weaker relation the boundary proof needs, and
      the one the H1-v3 domain uses: the framed content is existentially
      quantified, since a recipient may hand its caller a decoded content
      (§6.1) (HS-F10), and the obligation is required only on the streams a
      compliant sender produces, so leniency outside the domain does not
      put a recipient outside the class (HS-F11).  Nothing says the
      recipient's parse is in [Allowed], and nothing fixes what it does with
      a non-compliant stream: it may reject, wait or close.
    - [spec_end_framed], [spec_end] (HS27, HS28): on a [SpecSends] message
      followed by anything, every accept that meets the framing obligation
      splits the head exactly where the sender did, reads the same fields,
      and ends exactly at the end of the message.  This is HS-O2 for these
      recipient obligations: RFCReaderAccept(x, r) => CorrectBoundary(x, r),
      with no claim that the recipient's behaviour is expressible in
      [Allowed], and none about the content it hands on.
    - [hs_h1v3_no] (HS29): NO on H1-v3, the domain whose senders are
      [SpecSends] and whose recipients meet [RfcFramesOn SpecSends].  The
      reduction [hs_reduction_reader] is HS-II-A's [hs_h1_reduction] with
      the recipient hypothesis weakened from [HSDomain.ReaderCompliant]
      (an accept of [Allowed]) to a boundary obligation, so the H1-v3
      answer does not go through [Allowed] at all.  [hs_h1v3_nonvacuous]
      gives a two-hop execution in the domain.

    The audit of [Grammar.v] against the RFC ABNF (HS21-HS23) is in
    docs/hs-ii-b-v1.md; the grammar facts this file proves by computation
    ([token_not_lf] and the other [not_lf] facts, [colon_not_tchar]) are
    the machine-checked part of it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore HSDomain HSMain HSSend.
Import ListNotations.

(** ** Lines (RFC 9112 §2.2)

    A line is terminated by CRLF; a recipient reads it up to the first LF,
    so a protocol element inside a line carries no LF.  [LineOk] is what the
    recipient obligations below assume of the head lines, and what the
    grammar gives for the sender's. *)

Definition not_lf (b : byte) : bool := negb (byte_eqb b LF).
Definition NoLF (u : bytes) : Prop := Forall (fun b => not_lf b = true) u.
Definition LineOk (l : bytes) : Prop := l <> [] /\ NoLF l.
Definition hdlines (ls : list bytes) : bytes := flat_map (fun l => l ++ CRLF_b) ls.

Lemma hdlines_cons l ls : hdlines (l :: ls) = l ++ CRLF_b ++ hdlines ls.
Proof. cbn [hdlines flat_map]. rewrite <- app_assoc. reflexivity. Qed.

(** A CRLF-terminated LF-free line determines where it ends. *)
Lemma hdline_inj l1 r1 l2 r2 : NoLF l1 -> NoLF l2 ->
  l1 ++ CRLF_b ++ r1 = l2 ++ CRLF_b ++ r2 -> l1 = l2 /\ r1 = r2.
Proof.
  revert l2. induction l1 as [|b l1 IH]; intros l2 H1 H2 E; unfold CRLF_b in E; cbn [app] in E.
  - destruct l2 as [|c l2]; cbn [app] in E.
    + injection E as E. split; [reflexivity|exact E].
    + exfalso. injection E as Ec E. subst c. destruct l2 as [|d l2]; cbn [app] in E.
      * injection E as E. discriminate E.
      * injection E as Ed E. subst d. inversion H2 as [|? ? _ Ht]; subst.
        inversion Ht as [|? ? Hd _]; subst. vm_compute in Hd. discriminate Hd.
  - destruct l2 as [|c l2]; cbn [app] in E.
    + exfalso. injection E as Ec E. subst b. destruct l1 as [|d l1]; cbn [app] in E.
      * injection E as E. discriminate E.
      * injection E as Ed E. subst d. inversion H1 as [|? ? _ Ht]; subst.
        inversion Ht as [|? ? Hd _]; subst. vm_compute in Hd. discriminate Hd.
    + injection E as Ec E. subst c. inversion H1; inversion H2; subst.
      destruct (IH l2 ltac:(assumption) ltac:(assumption) E) as [-> ->]. split; reflexivity.
Qed.

(** The head section - the lines up to the first empty line - determines
    both its lines and where the body starts. *)
Lemma hdlines_inj ls1 a1 ls2 a2 : Forall LineOk ls1 -> Forall LineOk ls2 ->
  hdlines ls1 ++ CRLF_b ++ a1 = hdlines ls2 ++ CRLF_b ++ a2 -> ls1 = ls2 /\ a1 = a2.
Proof.
  revert ls2. induction ls1 as [|l1 ls1 IH]; intros ls2 H1 H2 E.
  - destruct ls2 as [|l2 ls2].
    + split; [reflexivity|]. cbn [hdlines flat_map app] in E. unfold CRLF_b in E.
      injection E as E. exact E.
    + exfalso. inversion H2 as [|? ? [Hne Hlf] _]; subst.
      rewrite hdlines_cons, <- !app_assoc in E.
      change (hdlines [] ++ CRLF_b ++ a1) with ([] ++ CRLF_b ++ a1) in E.
      destruct (hdline_inj [] a1 l2 (hdlines ls2 ++ CRLF_b ++ a2) (Forall_nil _) Hlf E) as [E1 _].
      exact (Hne (eq_sym E1)).
  - destruct ls2 as [|l2 ls2].
    + exfalso. inversion H1 as [|? ? [Hne Hlf] _]; subst.
      rewrite hdlines_cons, <- !app_assoc in E.
      change (hdlines [] ++ CRLF_b ++ a2) with ([] ++ CRLF_b ++ a2) in E.
      destruct (hdline_inj l1 (hdlines ls1 ++ CRLF_b ++ a1) [] a2 Hlf (Forall_nil _) E) as [E1 _].
      exact (Hne E1).
    + inversion H1 as [|? ? [_ Hlf1] Hs1]; inversion H2 as [|? ? [_ Hlf2] Hs2]; subst.
      rewrite !hdlines_cons, <- !app_assoc in E.
      destruct (hdline_inj l1 _ l2 _ Hlf1 Hlf2 E) as [-> E'].
      destruct (IH ls2 Hs1 Hs2 E') as [-> ->]. split; reflexivity.
Qed.

(** ** HS22: grammar facts used below, decided by computation

    [Grammar.v]'s rules for the protocol elements inside a line carry no LF
    (so [LineOk] holds for the sender's lines), and a field name carries no
    colon (so a field line splits at its first colon). *)

Lemma token_not_lf : alpha_ok not_lf token = true. Proof. vm_compute. reflexivity. Qed.
Lemma target_not_lf : alpha_ok not_lf request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma version_not_lf : alpha_ok not_lf HTTP_version = true. Proof. vm_compute. reflexivity. Qed.
Lemma flr_not_lf : alpha_ok not_lf field_line_rest = true. Proof. vm_compute. reflexivity. Qed.
Lemma zeros_not_lf : alpha_ok not_lf zeros = true. Proof. vm_compute. reflexivity. Qed.
Lemma ext_not_lf : alpha_ok not_lf chunk_ext = true. Proof. vm_compute. reflexivity. Qed.
Lemma size_not_lf : alpha_ok not_lf chunk_size = true. Proof. vm_compute. reflexivity. Qed.
Lemma colon_not_tchar : matchb tchar [COLON] = false. Proof. vm_compute. reflexivity. Qed.

Lemma nolf_of r u : alpha_ok not_lf r = true -> matches r u -> NoLF u.
Proof. intros Ha Hm. exact (alpha_ok_sound _ _ _ Ha Hm). Qed.

Lemma nolf_app u v : NoLF u -> NoLF v -> NoLF (u ++ v).
Proof. intros Hu Hv. apply Forall_app. split; assumption. Qed.

Lemma nolf_sp : NoLF [SP].
Proof. repeat constructor. Qed.

(** ** Field lines on bytes (RFC 9112 §5.1)

    [field_line] is the whole line as one rule: [field-name ":" OWS
    field-value OWS].  [decode_line] is the field the line carries: the name
    before the first colon, and the value after it with OWS trimmed (RFC
    9110 §5.5). *)

Definition field_line : rule := RSeq field_name (RSeq (RChar COLON) field_line_rest).

Definition decode_line (l : bytes) : option field :=
  match split_first COLON l with
  | Some (n, r) => Some (n, trim r)
  | None => None
  end.

Lemma token_no_colon n : matches field_name n -> ~ In COLON n.
Proof.
  intros Hm Hin.
  pose proof (alpha_ok_sound _ _ _ token_not_colon Hm) as A. rewrite Forall_forall in A.
  pose proof (A COLON Hin) as H. unfold not_colon in H.
  rewrite (proj2 (byte_eqb_eq COLON COLON) eq_refl) in H. discriminate H.
Qed.

Lemma field_line_split l : matches field_line l ->
  exists n r, l = n ++ COLON :: r /\ matches field_name n /\ matches field_line_rest r.
Proof.
  intros H. inversion H as [| | ? ? n u1 Hn Hu1 El| | | |]; subst.
  inversion Hu1 as [| | ? ? c u2 Hc Hu2 E2| | | |]; subst.
  inversion Hc as [|lo hi b Hb E| | | | |]; subst.
  assert (b = COLON).
  { apply bnat_inj. revert Hb. unfold COLON. vm_compute (bnat x3a). lia. }
  subst b. exists n, u2. cbn [app]. split; [reflexivity|]. split; assumption.
Qed.

Lemma decode_line_split n r : matches field_name n ->
  decode_line (n ++ COLON :: r) = Some (n, trim r).
Proof.
  intros Hn. unfold decode_line. rewrite (split_first_app COLON n r (token_no_colon n Hn)).
  reflexivity.
Qed.

(** A field line is non-empty and LF-free. *)
Lemma field_line_ok l : matches field_line l -> LineOk l.
Proof.
  intros H. destruct (field_line_split l H) as (n & r & -> & Hn & Hr). split.
  - destruct n as [|b n]; cbn [app]; discriminate.
  - apply nolf_app; [exact (nolf_of _ _ token_not_lf Hn)|].
    constructor; [reflexivity|exact (nolf_of _ _ flr_not_lf Hr)].
Qed.

(** The field a line carries, as [HSSend] writes it: [xfield_ok] on the
    (name, raw) pair and [trimf] for the carried field. *)
Lemma field_line_xfield n r : matches field_name n -> matches field_line_rest r ->
  xfield_ok (n, r) = true /\ trimf (n, r) = (n, trim r) /\ ser_field (n, r) = (n ++ COLON :: r) ++ CRLF_b.
Proof.
  intros Hn Hr. split; [|split].
  - unfold xfield_ok. cbn [fst snd].
    rewrite (proj2 (matchb_spec _ _) Hn), (proj2 (matchb_spec _ _) Hr). reflexivity.
  - reflexivity.
  - unfold ser_field. cbn [fst snd]. rewrite <- app_assoc. reflexivity.
Qed.

(** The fields a list of field lines carries, as [HSSend] writes them. *)
Lemma lines_fields ls : Forall (matches field_line) ls ->
  exists fs, map decode_line ls = map (fun f => Some (trimf f)) fs /\
             forallb xfield_ok fs = true /\ flat_map ser_field fs = hdlines ls.
Proof.
  induction 1 as [|l ls Hl Hls (fs & Em & Hok & Es)].
  - exists []. split; [reflexivity|]. split; reflexivity.
  - destruct (field_line_split l Hl) as (n & r & -> & Hn & Hr).
    destruct (field_line_xfield n r Hn Hr) as (Hx & _ & Esf).
    exists ((n, r) :: fs). split; [|split].
    + cbn [map]. rewrite decode_line_split by exact Hn. rewrite Em. unfold trimf. cbn [fst snd]. reflexivity.
    + apply andb_true_iff. split; [exact Hx|exact Hok].
    + unfold hdlines in Es |- *. cbn [flat_map]. rewrite Es.
      unfold ser_field. cbn [fst snd]. rewrite <- !app_assoc. cbn [app].
      rewrite <- !app_assoc. reflexivity.
Qed.

Lemma map_Some_inj {A} (u v : list A) : map Some u = map Some v -> u = v.
Proof.
  revert v. induction u as [|a u IH]; intros [|b v] E; cbn in E; try discriminate; [reflexivity|].
  injection E as -> E. rewrite (IH v E). reflexivity.
Qed.

(** ** HS24 (body): the chunked body on bytes (RFC 9112 §7.1)

        chunked-body = *chunk last-chunk trailer-section CRLF
        chunk        = chunk-size [ chunk-ext ] CRLF chunk-data CRLF
        last-chunk   = 1*("0") [ chunk-ext ] CRLF

    [CBody x c ls x']: the bytes of [x] up to [x'] are a chunked body
    carrying content [c] and trailer lines [ls].  Chunks are not a list
    here: the relation is read off the ABNF line by line, like
    [Spec.Chunked] but with the trailer section left undecoded. *)
Inductive CBody : bytes -> bytes -> list bytes -> bytes -> Prop :=
| CB_last x zs e ls x' :
    matches zeros zs -> matches chunk_ext e -> Forall (matches field_line) ls ->
    x = (zs ++ e) ++ CRLF_b ++ hdlines ls ++ CRLF_b ++ x' ->
    CBody x [] ls x'
| CB_chunk x hs e d x1 c ls x' :
    matches chunk_size hs -> matches chunk_ext e -> hex_value hs = length d -> d <> [] ->
    x = (hs ++ e) ++ CRLF_b ++ d ++ CRLF_b ++ x1 ->
    CBody x1 c ls x' ->
    CBody x (d ++ c) ls x'.

Lemma cbody_suffix x c ls x' y : CBody x c ls x' -> CBody (x ++ y) c ls (x' ++ y).
Proof.
  induction 1 as [x zs e ls x' Hz He Hls ->|x hs e d x1 c ls x' Hs He Hv Hne -> HC IH].
  - eapply CB_last; [exact Hz|exact He|exact Hls|rewrite <- !app_assoc; reflexivity].
  - eapply CB_chunk with (x1 := x1 ++ y);
      [exact Hs|exact He|exact Hv|exact Hne|rewrite <- !app_assoc; reflexivity|exact IH].
Qed.

Lemma zeros_chunk_size zs : matches zeros zs -> matches chunk_size zs.
Proof.
  intros Hz. apply plus_of; [eapply not_nullable_nonempty; [exact zeros_nn|exact Hz]|].
  eapply Forall_impl; [|exact (alpha_ok_sound _ _ _ zeros_hexdig Hz)].
  intros b Hb. unfold is_hexdig in Hb. exact Hb.
Qed.

Lemma zeros_value zs : matches zeros zs -> hex_value zs = 0.
Proof.
  intros Hz. apply hex_value_zeros.
  eapply Forall_impl; [|exact (alpha_ok_sound _ _ _ zeros_zero Hz)].
  intros b Hb. apply byte_eqb_eq. exact Hb.
Qed.

(** A chunk line splits at the end of its size: the size is a run of
    HEXDIG and a non-empty chunk-ext starts with a byte that is not
    ([Facts.chunk_ext_first]). *)
Lemma size_hexdig : alpha_ok is_hexdig chunk_size = true. Proof. vm_compute. reflexivity. Qed.

Lemma size_ext_split zs e hs e' : matches chunk_size zs -> matches chunk_ext e ->
  matches chunk_size hs -> matches chunk_ext e' -> zs ++ e = hs ++ e' -> zs = hs /\ e = e'.
Proof.
  intros Hz He Hh He' E.
  assert (Hc : forall a w c u g, matches chunk_size a -> a = w ++ c :: u ->
            matches chunk_ext (c :: g) -> False).
  { intros a w c u g Ha Ea Hg.
    pose proof (first_ok_sound _ _ _ _ chunk_ext_first Hg) as Hn. unfold not_hexdig in Hn.
    pose proof (alpha_ok_sound _ _ _ size_hexdig Ha) as Fa. rewrite Forall_forall in Fa.
    rewrite Ea in Fa. pose proof (Fa c ltac:(apply in_or_app; right; left; reflexivity)) as Hx.
    rewrite Hx in Hn. discriminate Hn. }
  destruct (app_eq_app _ _ _ _ E) as (w & [[E1 E2]|[E1 E2]]).
  - destruct w as [|c w].
    + rewrite app_nil_r in E1. subst zs. cbn [app] in E2. split; [reflexivity|exact (eq_sym E2)].
    + exfalso. cbn [app] in E2. subst e'. exact (Hc zs hs c w (w ++ e) Hz E1 He').
  - destruct w as [|c w].
    + rewrite app_nil_r in E1. subst hs. cbn [app] in E2. split; [reflexivity|exact E2].
    + exfalso. cbn [app] in E2. subst e. exact (Hc hs zs c w (w ++ e') Hh E1 He).
Qed.

Lemma app_split_len (u v u' v' : bytes) : length u = length u' -> u ++ v = u' ++ v' -> u = u' /\ v = v'.
Proof.
  revert u'. induction u as [|b u IH]; intros [|c u'] L E; cbn in L; try discriminate.
  - split; [reflexivity|exact E].
  - cbn in E. injection E as -> E. injection L as L.
    destruct (IH u' L E) as [-> ->]. split; reflexivity.
Qed.

(** A chunked body determines its content, its trailer lines and where it
    ends: the size line is read as a whole and fixes the data length. *)
Lemma cbody_unique x c ls x' c2 ls2 x2 :
  CBody x c ls x' -> CBody x c2 ls2 x2 -> c = c2 /\ ls = ls2 /\ x' = x2.
Proof.
  intros H. revert c2 ls2 x2. induction H as
    [x zs e ls x' Hz He Hls Ex|x hs e d x1 c ls x' Hs He Hv Hne Ex HC IH]; intros c2 ls2 x2 H'.
  - inversion H' as [? zs3 e3 ls3 x3 Hz3 He3 Hls3 Ex3|? hs3 e3 d3 x13 c3 ls3 x3 Hs3 He3 Hv3 Hne3 Ex3 HC3];
      subst x2 c2 ls2; rewrite Ex in Ex3.
    + destruct (hdline_inj (zs ++ e) _ (zs3 ++ e3) _
                 (nolf_app _ _ (nolf_of _ _ zeros_not_lf Hz) (nolf_of _ _ ext_not_lf He))
                 (nolf_app _ _ (nolf_of _ _ zeros_not_lf Hz3) (nolf_of _ _ ext_not_lf He3))
                 Ex3) as [El E'].
      destruct (size_ext_split zs e zs3 e3 (zeros_chunk_size _ Hz) He (zeros_chunk_size _ Hz3) He3 El)
        as [-> ->].
      destruct (hdlines_inj ls _ ls3 _
                 (Forall_impl _ field_line_ok Hls) (Forall_impl _ field_line_ok Hls3) E') as [-> ->].
      split; [reflexivity|]. split; reflexivity.
    + exfalso.
      destruct (hdline_inj (zs ++ e) _ (hs3 ++ e3) _
                 (nolf_app _ _ (nolf_of _ _ zeros_not_lf Hz) (nolf_of _ _ ext_not_lf He))
                 (nolf_app _ _ (nolf_of _ _ size_not_lf Hs3) (nolf_of _ _ ext_not_lf He3))
                 Ex3) as [El _].
      destruct (size_ext_split zs e hs3 e3 (zeros_chunk_size _ Hz) He Hs3 He3 El) as [<- _].
      rewrite (zeros_value _ Hz) in Hv3. destruct d3 as [|b d3]; [exact (Hne3 eq_refl)|cbn in Hv3; lia].
  - inversion H' as [? zs3 e3 ls3 x3 Hz3 He3 Hls3 Ex3|? hs3 e3 d3 x13 c3 ls3 x3 Hs3 He3 Hv3 Hne3 Ex3 HC3];
      subst x2 c2 ls2; rewrite Ex in Ex3.
    + exfalso.
      destruct (hdline_inj (hs ++ e) _ (zs3 ++ e3) _
                 (nolf_app _ _ (nolf_of _ _ size_not_lf Hs) (nolf_of _ _ ext_not_lf He))
                 (nolf_app _ _ (nolf_of _ _ zeros_not_lf Hz3) (nolf_of _ _ ext_not_lf He3))
                 Ex3) as [El _].
      destruct (size_ext_split hs e zs3 e3 Hs He (zeros_chunk_size _ Hz3) He3 El) as [-> _].
      rewrite (zeros_value _ Hz3) in Hv. destruct d as [|b d]; [exact (Hne eq_refl)|cbn in Hv; lia].
    + destruct (hdline_inj (hs ++ e) _ (hs3 ++ e3) _
                 (nolf_app _ _ (nolf_of _ _ size_not_lf Hs) (nolf_of _ _ ext_not_lf He))
                 (nolf_app _ _ (nolf_of _ _ size_not_lf Hs3) (nolf_of _ _ ext_not_lf He3))
                 Ex3) as [El E'].
      destruct (size_ext_split hs e hs3 e3 Hs He Hs3 He3 El) as [-> ->].
      assert (Ld : length d = length d3) by (rewrite <- Hv, <- Hv3; reflexivity).
      destruct (app_split_len d _ d3 _ Ld E') as [-> E2].
      unfold CRLF_b in E2. injection E2 as E2.
      destruct (IH c3 ls3 x3 ltac:(rewrite E2; exact HC3)) as (-> & -> & ->).
      split; [reflexivity|]. split; reflexivity.
Qed.

(** ** HS26: the message body a recipient must read (RFC 9112 §6.3)

    For the fields [gs] the head carries, §6.3 fixes which bytes after the
    header section belong to the request: the chunked body when
    Transfer-Encoding is present and ends in chunked (items 3 and 4), the
    Content-Length octets when it is absent (item 5), and nothing when
    neither is present (item 7, "the message body length is zero").  The
    relation is on bytes and mentions neither [Allowed] nor a [Profile]. *)
Definition te_chunked_last (gs : list field) : Prop :=
  field_values s_transfer_encoding gs <> [] /\ te_elems gs <> [] /\
  Forall (matches transfer_coding) (te_elems gs) /\
  last (map coding_name (te_elems gs)) [] = s_chunked.

Inductive BodyBytes (gs : list field) : bytes -> bytes -> list field -> bytes -> Prop :=
| BB_chunked x c ls tr x' :
    te_chunked_last gs -> CBody x c ls x' -> map decode_line ls = map Some tr ->
    BodyBytes gs x c tr x'
| BB_length x n body x' :
    field_values s_transfer_encoding gs = [] ->
    cl_elems (field_values s_content_length gs) <> [] ->
    Forall (matches content_length) (cl_elems (field_values s_content_length gs)) ->
    Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length gs)) ->
    x = body ++ x' -> length body = n ->
    BodyBytes gs x body [] x'
| BB_none x :
    field_values s_transfer_encoding gs = [] ->
    field_values s_content_length gs = [] ->
    BodyBytes gs x [] [] x.

Lemma body_bytes_suffix gs x c tr x' y :
  BodyBytes gs x c tr x' -> BodyBytes gs (x ++ y) c tr (x' ++ y).
Proof.
  induction 1 as [x c ls tr x' Hte HC Hd|x n body x' Hte Hne Hm Hv -> Hl|x Hte Hcl].
  - eapply BB_chunked; [exact Hte|exact (cbody_suffix _ _ _ _ y HC)|exact Hd].
  - eapply BB_length; [exact Hte|exact Hne|exact Hm|exact Hv| |exact Hl].
    rewrite <- app_assoc. reflexivity.
  - apply BB_none; assumption.
Qed.

(** HS28: the fields of the head fix where the message ends. *)
Lemma body_bytes_unique gs x c tr x' c2 tr2 x2 :
  BodyBytes gs x c tr x' -> BodyBytes gs x c2 tr2 x2 -> x' = x2.
Proof.
  intros H H'. destruct H as [x c ls tr x' (Hte & _) HC _|x n body x' Hte Hne Hm Hv Ex Hl|x Hte Hcl].
  - destruct H' as [? c3 ls3 tr3 x3 _ HC3 _|? n3 body3 x3 Hte3 _ _ _ _ _|? Hte3 _].
    + exact (proj2 (proj2 (cbody_unique _ _ _ _ _ _ _ HC HC3))).
    + exfalso. exact (Hte Hte3).
    + exfalso. exact (Hte Hte3).
  - destruct H' as [? c3 ls3 tr3 x3 (Hte3 & _) _ _|? n3 body3 x3 _ Hne3 _ Hv3 Ex3 Hl3|? _ Hcl3].
    + exfalso. exact (Hte3 Hte).
    + assert (Ln : n = n3).
      { destruct (cl_elems (field_values s_content_length gs)) as [|e0 es] eqn:Ecl;
          [exact (match Hne eq_refl with end)|].
        inversion Hv as [|? ? Hn0 _]; inversion Hv3 as [|? ? Hn3 _]; subst.
        rewrite <- Hn0, <- Hn3. reflexivity. }
      rewrite Ex in Ex3.
      exact (proj2 (app_split_len body _ body3 _ ltac:(rewrite Hl, Hl3, Ln; reflexivity) Ex3)).
    + exfalso. apply Hne. rewrite Hcl3. reflexivity.
  - destruct H' as [? c3 ls3 tr3 x3 (Hte3 & _) _ _|? n3 body3 x3 _ Hne3 _ _ _ _|? _ _].
    + exfalso. exact (Hte3 Hte).
    + exfalso. apply Hne3. rewrite Hcl. reflexivity.
    + reflexivity.
Qed.

(** ** HS24: the specification sender

    One message: the request-line and the field lines, each a byte string
    in the grammar (RFC 9112 §3, §5.1), then the empty line that ends the
    header section (§2.1), then body bytes framed by §6.3.  Besides the
    grammar, the sender obligations are those of RFC 9112 §3.2 (exactly one
    valid Host, a target form the method allows, no userinfo), §6.1-§6.2
    (no Content-Length beside Transfer-Encoding, chunked applied once),
    §6.3 and RFC 9110 §8.6 (Content-Length is one field line of 1*DIGIT
    equal to the content length - §5.3 forbids repeating a non-list field)
    and no CONNECT (its tunnel data is out of scope, HS-O3). *)

Definition SpecHead (m t : bytes) (ls : list bytes) : bytes :=
  hdlines ((m ++ SP :: t ++ SP :: s_HTTP11) :: ls) ++ CRLF_b.

Definition SpecSends (x : bytes) : Prop :=
  exists m t ls gs bb c tr,
    x = SpecHead m t ls ++ bb /\
    matches method_r m /\ matches request_target t /\
    bytes_eqb m s_CONNECT = false /\ target_ok strict m t = true /\
    Forall (matches field_line) ls /\ map decode_line ls = map Some gs /\
    host_ok 1 gs = true /\
    length (field_values s_content_length gs) <= 1 /\
    Forall (matches content_length) (field_values s_content_length gs) /\
    (field_values s_transfer_encoding gs <> [] ->
       field_values s_content_length gs = [] /\ te_once gs) /\
    BodyBytes gs bb c tr [].

(** The request-line is a non-empty LF-free line. *)
Lemma reqline_ok m t : matches method_r m -> matches request_target t ->
  LineOk (m ++ SP :: t ++ SP :: s_HTTP11).
Proof.
  intros Hm Ht. split.
  - destruct m as [|b m]; cbn [app]; [|discriminate].
    exfalso. exact (not_nullable_nonempty _ _ token_nn Hm eq_refl).
  - apply nolf_app; [exact (nolf_of _ _ token_not_lf Hm)|].
    constructor; [reflexivity|]. apply nolf_app; [exact (nolf_of _ _ target_not_lf Ht)|].
    constructor; [reflexivity|].
    exact (nolf_of _ _ version_not_lf (proj1 (matchb_spec HTTP_version s_HTTP11) eq_refl)).
Qed.

Lemma spec_sends_nonempty x : SpecSends x -> 0 < length x.
Proof.
  intros (m & t & ls & gs & bb & c & tr & -> & Hm & Ht & _).
  unfold SpecHead, hdlines. cbn [flat_map].
  destruct (reqline_ok m t Hm Ht) as [Hne _].
  destruct (m ++ SP :: t ++ SP :: s_HTTP11) as [|b u] eqn:E; [exact (match Hne eq_refl with end)|].
  cbn [app length]. lia.
Qed.

(** ** HS25: every specification message is an [RfcSends] write *)

Lemma cbody_chunks x c ls x' : CBody x c ls x' ->
  exists cs zs le fs,
    x = xchunks cs zs le fs ++ x' /\ concat (map c3_data cs) = c /\
    forallb xch_ok cs = true /\ matchb zeros zs = true /\ ext_ok le = true /\
    forallb xfield_ok fs = true /\ map decode_line ls = map (fun f => Some (trimf f)) fs.
Proof.
  induction 1 as [x zs e ls x' Hz He Hls ->
                 |x hs e d x1 c ls x' Hs He Hv Hne -> HC (cs & zs & le & fs & Ex & Ec & Hcs & Hzb & Hle & Hfs & Em)].
  - destruct (lines_fields ls Hls) as (fs & Em & Hfs & Es).
    exists [], zs, e, fs. split.
    + unfold xchunks. cbn [flat_map]. rewrite Es. rewrite <- !app_assoc. reflexivity.
    + split; [reflexivity|]. split; [reflexivity|].
      split; [exact (proj2 (matchb_spec _ _) Hz)|].
      split; [exact (proj2 (matchb_spec _ _) He)|]. split; [exact Hfs|exact Em].
  - exists ((hs, e, d) :: cs), zs, le, fs. split.
    + rewrite Ex. unfold xchunks. cbn [flat_map xch_bytes]. rewrite <- !app_assoc. reflexivity.
    + split.
      * cbn [map concat c3_data snd]. rewrite Ec. reflexivity.
      * split; [|split; [exact Hzb|split; [exact Hle|split; [exact Hfs|exact Em]]]].
        cbn [forallb]. rewrite Hcs, andb_true_r. cbn [xch_ok]. unfold ext_ok.
        rewrite (proj2 (matchb_spec _ _) Hs), (proj2 (matchb_spec _ _) He), Hv, Nat.eqb_refl.
        destruct d as [|b d]; [exact (match Hne eq_refl with end)|reflexivity].
Qed.

Lemma cl_ok_of gs body n :
  length (field_values s_content_length gs) <= 1 ->
  Forall (matches content_length) (field_values s_content_length gs) ->
  cl_elems (field_values s_content_length gs) <> [] ->
  Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length gs)) ->
  length body = n -> cl_ok gs body = true.
Proof.
  intros Hlen Hm Hne Hv Hl. unfold cl_ok.
  destruct (field_values s_content_length gs) as [|v [|v' vs]] eqn:Ecl.
  - exfalso. apply Hne. reflexivity.
  - inversion Hm as [|? ? Hc _].
    rewrite (cl_elems_single v Hc) in Hv. inversion Hv as [|? ? Hd _].
    rewrite (proj2 (matchb_spec _ _) Hc), Hd, Hl, Nat.eqb_refl. reflexivity.
  - exfalso. cbn in Hlen. lia.
Qed.

Lemma body_bytes_write gs bb c tr :
  BodyBytes gs bb c tr [] ->
  length (field_values s_content_length gs) <= 1 ->
  Forall (matches content_length) (field_values s_content_length gs) ->
  (field_values s_transfer_encoding gs <> [] ->
     field_values s_content_length gs = [] /\ te_once gs) ->
  exists fr, xfr_ok gs fr c /\ xpayload fr c = bb /\ xtr fr = tr.
Proof.
  intros H Hlen Hm Hte1.
  inversion H as [x1 c1 ls1 tr1 x1' Hte HC Hd|x1 n body x1' Hte Hne Hcm Hv Ex Hl|x1 Hte Hcl]; subst.
  - destruct Hte as (Hnn & Hne & Hfa & Hlast).
    destruct (cbody_chunks _ _ _ _ HC) as (cs & zs & le & fs & Ex & Ec & Hcs & Hzb & Hle & Hfs & Em).
    rewrite app_nil_r in Ex.
    destruct (Hte1 Hnn) as [Hcl Honce].
    assert (Etr : tr = map trimf fs).
    { apply map_Some_inj. rewrite <- Hd. rewrite Em, map_map. reflexivity. }
    exists (XChunk cs zs le fs). split; [|split].
    + cbn [xfr_ok]. unfold te_frames. repeat split; try assumption.
    + cbn [xpayload]. exact (eq_sym Ex).
    + cbn [xtr]. exact (eq_sym Etr).
  - exists XLen. split; [|split].
    + cbn [xfr_ok]. split; [exact Hte|].
      exact (cl_ok_of gs c (length c) Hlen Hm Hne Hv eq_refl).
    + cbn [xpayload]. rewrite app_nil_r. reflexivity.
    + reflexivity.
  - exists XLen. split; [|split].
    + cbn [xfr_ok]. split; [exact Hte|]. unfold cl_ok. rewrite Hcl. reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

Theorem spec_sends_covered x : SpecSends x -> exists w, RfcSends w /\ xw_bytes w = x.
Proof.
  intros (m & t & ls & gs & bb & c & tr & -> & Hm & Ht & Hcn & Htg & Hls & Hdec & Hho & Hlen & Hcm & Hte1 & Hbb).
  destruct (lines_fields ls Hls) as (fs & Em & Hfs & Es).
  assert (Egs : map trimf fs = gs).
  { apply map_Some_inj. rewrite <- Hdec, Em, map_map. reflexivity. }
  destruct (body_bytes_write gs bb c tr Hbb Hlen Hcm Hte1) as (fr & Hfr & Epay & _).
  exists (mkXw m t fs fr c). split.
  - split.
    + unfold xser_ok. cbn [xw_m xw_t xw_fs].
      rewrite (proj2 (matchb_spec _ _) Hm), (proj2 (matchb_spec _ _) Ht), Htg, Hfs, Egs, Hho, Hcn.
      reflexivity.
    + cbn [xw_fs xw_fr xw_body]. rewrite Egs. exact Hfr.
  - unfold xw_bytes, SpecHead, hdlines. cbn [xw_m xw_t xw_fs xw_fr xw_body flat_map].
    rewrite Epay, Es. unfold hdlines. rewrite <- !app_assoc. cbn [app].
    rewrite <- !app_assoc. reflexivity.
Qed.

(** ** HS26: the recipient obligations of RFC 9112, independent of [Allowed]

    [RfcReads be]: the recipient takes nothing from no input, and whenever
    it takes a request from [x] leaving [rest], the bytes it consumed are a
    head and a body in the sense of the RFC text:
    - §2.1: an HTTP/1.1 message is a start-line, field lines, an empty
      line, then the body; §2.2: each line ends at the first LF, so a line
      of the head carries no LF, and the header section ends at the first
      empty line, so none of the head lines is empty;
    - §5.1, RFC 9110 §5.5: the fields of the request are the head's field
      lines, each decoded at its first colon with OWS trimmed;
    - §6.3: the body bytes are the ones those fields prescribe
      ([BodyBytes]).
    Nothing fixes what the recipient does with any other stream: it may
    reject it, wait for more, or close.  Nothing says its parse is an
    accept of [Allowed]. *)
Definition FramedAccept (x rest : bytes) : Prop :=
  exists rl ls gs z tr wire_body,
    x = hdlines (rl :: ls) ++ CRLF_b ++ z /\
    LineOk rl /\ Forall LineOk ls /\
    map decode_line ls = map Some gs /\
    BodyBytes gs z wire_body tr rest.

Definition RfcReads (be : backend) : Prop :=
  be [] = None /\
  forall x m t b rest, be x = Some (m, t, b, rest) ->
    exists rl ls gs z tr,
      x = hdlines (rl :: ls) ++ CRLF_b ++ z /\
      LineOk rl /\ Forall LineOk ls /\
      map decode_line ls = map Some gs /\
      BodyBytes gs z b tr rest.

(** HS-F10, HS-F11: the obligation the boundary proof actually needs.

    [RfcFramesOn P be]: on an input that extends a message of the class [P]
    - the only streams a compliant sender puts on the connection - an
      accept consumes a head and a body in the sense above.  Two things are
      weaker than in [RfcReads]:
    - HS-F10: the body [BodyBytes] frames is existentially quantified, so a
      recipient that hands its caller a *decoded* content (RFC 9112 §6.1
      lets a recipient decode a transfer coding) still meets the
      obligation; the boundary conclusion never mentions the content;
    - HS-F11: nothing is required of the recipient on inputs that no
      compliant sender produces.  A recipient with extra leniency outside
      the domain (RFC 9112 §2.2: it MAY recognize a single LF as a line
      terminator) is therefore inside the class, as long as it frames the
      domain's streams this way.
    [rfc_reads_frames]: [RfcReads] is the stronger relation. *)
Definition RfcFramesOn (P : bytes -> Prop) (be : backend) : Prop :=
  be [] = None /\
  forall x y m t b rest, P x -> be (x ++ y) = Some (m, t, b, rest) ->
    FramedAccept (x ++ y) rest.

Lemma rfc_reads_frames P be : RfcReads be -> RfcFramesOn P be.
Proof.
  intros [Hn Ha]. split; [exact Hn|]. intros x y m t b rest _ He.
  destruct (Ha _ _ _ _ _ He) as (rl & ls & gs & z & tr & Ex & Hrl & Hls & Hdec & Hbb).
  exists rl, ls, gs, z, tr, b. split; [exact Ex|]. split; [exact Hrl|]. split; [exact Hls|].
  split; [exact Hdec|exact Hbb].
Qed.

(** HS27, HS28: on a specification message followed by anything, every
    recipient that meets the framing obligation on the domain's streams
    splits the head where the sender did, reads the same fields, and stops
    at the end of the message: RFCReaderAccept(x, r) => CorrectBoundary(x, r).
    The content the recipient hands on plays no part (HS-F10). *)
Theorem spec_end_framed x y rest : SpecSends x -> FramedAccept (x ++ y) rest -> rest = y.
Proof.
  intros (m0 & t0 & ls & gs & bb & c & tr & Ex & Hm & Ht & _ & _ & Hls & Hdec & _ & _ & _ & _ & Hbb)
         (rl2 & ls2 & gs2 & z & tr2 & wb & Ex2 & Hrl2 & Hls2 & Hdec2 & Hbb2).
  set (rl := m0 ++ SP :: t0 ++ SP :: s_HTTP11) in *.
  assert (E : hdlines (rl :: ls) ++ CRLF_b ++ (bb ++ y) = hdlines (rl2 :: ls2) ++ CRLF_b ++ z).
  { rewrite <- Ex2, Ex. unfold SpecHead. rewrite <- !app_assoc. reflexivity. }
  destruct (hdlines_inj (rl :: ls) _ (rl2 :: ls2) _
              (Forall_cons _ (reqline_ok m0 t0 Hm Ht) (Forall_impl _ field_line_ok Hls))
              (Forall_cons _ Hrl2 Hls2) E) as [Els Ez].
  injection Els as _ <-.
  assert (Egs : gs = gs2) by (apply map_Some_inj; rewrite <- Hdec, <- Hdec2; reflexivity).
  subst gs2. rewrite <- Ez in Hbb2.
  pose proof (body_bytes_suffix gs bb c tr [] y Hbb) as Hbby. cbn [app] in Hbby.
  exact (eq_sym (body_bytes_unique _ _ _ _ _ _ _ _ Hbby Hbb2)).
Qed.

Theorem spec_end be x y m t b rest :
  SpecSends x -> RfcFramesOn SpecSends be -> be (x ++ y) = Some (m, t, b, rest) -> rest = y.
Proof.
  intros Hx [_ Hacc] He. exact (spec_end_framed x y rest Hx (Hacc _ _ _ _ _ _ Hx He)).
Qed.

Corollary spec_end_reads be x y m t b rest :
  SpecSends x -> RfcReads be -> be (x ++ y) = Some (m, t, b, rest) -> rest = y.
Proof. intros Hx Hr He. exact (spec_end be x y m t b rest Hx (rfc_reads_frames _ _ Hr) He). Qed.

(** ** HS29: NO on H1-v3

    H1-v3 is the domain whose senders are [SpecSends] and whose recipients
    meet [RfcFramesOn SpecSends].  The reduction is HS-II-A's
    [HSMain.hs_h1_reduction] with the recipient hypothesis weakened: there
    the recipient had to be [HSDomain.ReaderCompliant] (each accept an
    accept of [Allowed]) and the sender class had to satisfy
    [HSMain.SelfDelim]; here the recipient only has to take nothing from no
    input and to stop at the end of a compliant write ([Hbd]), which
    [spec_end] proves from the RFC obligations alone.  The boundary
    argument on the SD 1.0 carrier is the same. *)
Section GenR.
  Variables (W : Type) (wb : W -> bytes) (P : W -> Prop) (R : backend -> Prop).
  Hypotheses (HneW : NonEmptyW W wb P)
             (Hr0 : forall be, R be -> be [] = None)
             (Hbd : forall be w y m t b r, R be -> P w -> be (wb w ++ y) = Some (m, t, b, r) -> r = y).

  Definition GCompliantR (t : gexec W) : Prop :=
    forall k, k <= gx_n t -> Forall P (gx_ws t k) /\ R (gx_be t k).

  Lemma rends_prefix_r be : R be -> forall ws, Forall P ws -> forall fuel off,
    exists k, k <= length ws /\ rends be fuel off (gstream W wb ws) = firstn k (gcums W wb off ws).
  Proof.
    intros HR ws Hws fuel. revert ws Hws. induction fuel as [|f IH]; intros ws Hws off.
    - exists 0. split; [lia|reflexivity].
    - destruct ws as [|w ws].
      + exists 0. split; [lia|]. cbn [rends gstream flat_map]. rewrite (Hr0 be HR). reflexivity.
      + inversion Hws as [|? ? Hw Hws']; subst. cbn [gstream flat_map rends].
        fold (gstream W wb ws).
        destruct (be (wb w ++ gstream W wb ws)) as [[[[m t] b] r]|] eqn:E.
        * rewrite (Hbd be w (gstream W wb ws) m t b r HR Hw E).
          replace (length (wb w ++ gstream W wb ws) - length (gstream W wb ws)) with (length (wb w))
            by (rewrite length_app; lia).
          destruct (IH ws Hws' (off + length (wb w))) as (k & Lk & Ek).
          exists (S k). split; [cbn; lia|]. rewrite Ek. reflexivity.
        * exists 0. split; [lia|reflexivity].
  Qed.

  Theorem gpi_boundary_r ws be fuel : Forall P ws -> R be ->
    HopSI (gpi W wb ws be fuel) /\ Exclusive (hr (gpi W wb ws be fuel)).
  Proof.
    intros Hws HR.
    destruct (rends_prefix_r be HR ws Hws fuel 0) as (k & Lk & Ek).
    unfold gpi. rewrite Ek. set (cs := gcums W wb 0 ws).
    assert (Ic : Incr cs) by (apply (gcums_incr W wb P HneW); exact Hws).
    assert (Ie : Incr (firstn k cs)) by (apply incr_firstn; exact Ic).
    assert (Lc : length cs = length ws) by apply gcums_length.
    split.
    - unfold HopSI. cbn [hw hr]. intros m Hm. unfold h1_r in Hm. apply in_map_iff in Hm as (j & <- & Ij).
      apply in_seq in Ij. rewrite length_firstn in Ij.
      exists (WM j (prev cs j) (iv (prev cs j) (nth j cs 0))). split.
      + unfold h1_w. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
      + unfold Owns. cbn. unfold ms. rewrite prev_firstn_lt, nth_firstn_lt' by lia.
        split; [reflexivity|]. intros u Hu. exact Hu.
    - cbn [hr]. apply (h1_exclusive _ _ (firstn k cs)).
      split; [reflexivity|]. split; [reflexivity|]. intros j Lj. unfold ms.
      pose proof (Ie j Lj). lia.
  Qed.

  Theorem hs_reduction_reader : HSNo GCompliantR gx_n (gobs wb).
  Proof.
    apply hs_no_of_boundary. intros t C k Lk. destruct (C k Lk) as [Hw Hr].
    exact (gpi_boundary_r _ _ _ Hw Hr).
  Qed.
End GenR.

Definition H1v3 : gexec bytes -> Prop := GCompliantR bytes SpecSends (RfcFramesOn SpecSends).

Theorem hs_h1v3_no : HSNo H1v3 gx_n (gobs (fun x : bytes => x)).
Proof.
  apply (hs_reduction_reader bytes (fun x : bytes => x) SpecSends (RfcFramesOn SpecSends)).
  - exact spec_sends_nonempty.
  - intros be [H _]. exact H.
  - intros be w y m t b r HR Hw He. exact (spec_end be w y m t b r Hw HR He).
Qed.

Corollary hs_h1v3_not_yes : ~ HSYes H1v3 gx_n (gobs (fun x : bytes => x)).
Proof. apply hs_no_iff. exact hs_h1v3_no. Qed.

(** ** The H1-v3 domain is not empty

    "GET / HTTP/1.1" with "Host:a" and no body, and a recipient that takes
    that message and nothing else: it meets the obligations, since they say
    nothing about streams it does not accept. *)
Definition l_host : bytes := s_Host ++ COLON :: [x61].
Definition msg_get : bytes := SpecHead s_GET_m [x2f] [l_host].

Lemma msg_get_sends : SpecSends msg_get.
Proof.
  exists s_GET_m, [x2f], [l_host], [(s_Host, [x61])], [], [], [].
  split; [symmetry; apply app_nil_r|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [constructor; [apply matchb_spec; vm_compute; reflexivity|constructor]|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [vm_compute; constructor|].
  split; [intros H; exfalso; apply H; vm_compute; reflexivity|].
  apply BB_none; vm_compute; reflexivity.
Qed.

Definition be_one : backend := fun x =>
  if bytes_eqb (firstn (length msg_get) x) msg_get
  then Some (s_GET_m, [x2f], [], skipn (length msg_get) x) else None.

Lemma be_one_reads : RfcReads be_one.
Proof.
  split; [vm_compute; reflexivity|].
  intros x m t b rest He. unfold be_one in He.
  destruct (bytes_eqb (firstn (length msg_get) x) msg_get) eqn:Ep; [|discriminate He].
  injection He as <- <- <- <-. apply bytes_eqb_eq in Ep.
  exists (s_GET_m ++ SP :: [x2f] ++ SP :: s_HTTP11), [l_host], [(s_Host, [x61])],
         (skipn (length msg_get) x), [].
  split.
  - rewrite <- (firstn_skipn (length msg_get) x) at 1. rewrite Ep.
    unfold msg_get, SpecHead, hdlines. cbn [flat_map]. rewrite <- !app_assoc. reflexivity.
  - split; [apply reqline_ok; apply matchb_spec; vm_compute; reflexivity|].
    split; [constructor; [apply field_line_ok; apply matchb_spec; vm_compute; reflexivity|constructor]|].
    split; [vm_compute; reflexivity|].
    apply BB_none; vm_compute; reflexivity.
Qed.

Definition t_v3 : gexec bytes := GX 1 (fun _ => [msg_get; msg_get]) (fun _ => be_one) (fun _ => 3).

Theorem hs_h1v3_nonvacuous :
  H1v3 t_v3 /\ (forall k, k <= 1 -> length (hr (gobs (fun x : bytes => x) t_v3 k)) = 2) /\
  ~ ChainSmuggling (gobs (fun x : bytes => x) t_v3) 1.
Proof.
  assert (C : H1v3 t_v3).
  { intros k _. split.
    - constructor; [exact msg_get_sends|constructor; [exact msg_get_sends|constructor]].
    - exact (rfc_reads_frames SpecSends be_one be_one_reads). }
  split; [exact C|]. split; [intros k _; vm_compute; reflexivity|exact (hs_h1v3_no _ C)].
Qed.
