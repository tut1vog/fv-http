(** RFC 9110 §§2–8. Layer boundaries for primitive decoders, frame
    syntax, intermediaries, field definitions and external formats. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional
  Server HFVia HFContext HFUri HFResource HFOrigin HFAuthority HFConformance HFVersion HFSyntax
  HFField HFStatus HFProxy HFRole HFMessage HFRepr HFFieldPolicyMeaning HFCoreAudit
  HFDecode HFOctets HFH1TransferEnd HFH1Sections.
From FvHttp Require HFH2Frames HFH2Message HFH2Envelope HFH3Frames HFH3ControlWire.
Import ListNotations String.StringSyntax.

(** No call to the unbounded parser before checking a finite prefix.
    The guard inspects at most limit + 1 constructors. *)
Fixpoint fits (limit : nat) (xs : bytes) :=
  match xs,limit with
  | [],_ => true
  | _::_,0 => false
  | _::tail,S n => fits n tail
  end.
Theorem fits_exact n xs : fits n xs = true <-> length xs <= n.
Proof.
  revert xs. induction n as [|n IH]; intros [|b xs]; cbn;
    try rewrite IH; split; intros; auto; try discriminate; lia.
Qed.
Definition inspect {A} limit (parse : bytes -> option A) input :=
  if fits limit input then parse input else None.
Theorem skip_oversize {A} limit (parse : bytes -> option A) w :
  limit < length w -> inspect limit parse w = None.
Proof.
  intros L. unfold inspect. destruct (fits limit w) eqn:F; auto.
  apply fits_exact in F. lia.
Qed.

Definition size xs := list_sum (map (fun w : bytes => S (length w)) xs).
Lemma cons_size b xs : xs <> [] -> size (cons_hd b xs) = S (size xs).
Proof. destruct xs; [contradiction|reflexivity]. Qed.
Theorem split_bound sep w q e :
  size (qsplit sep q e w) = S (length w).
Proof.
  revert q e. induction w as [|b w IH]; intros q e; [reflexivity|].
  cbn [qsplit length]. destruct q,e,(byte_eqb b BSL),(byte_eqb b DQ),(byte_eqb b sep);
    try rewrite cons_size by apply qsplit_ne;
    try (rewrite IH; reflexivity);
    change (S (size (qsplit sep false false w)) = S (S (length w)));
    rewrite IH; reflexivity.
Qed.
Definition read_list limit budget := inspect limit (read_bounded budget).
Theorem budgeted_members limit budget E xs wire :
  (forall e, E e -> Solid COMMA e) -> Recv COMMA E xs wire ->
  (read_list limit budget wire = Some xs <->
    length wire <= limit /\ length (slots wire) - length xs <= budget).
Proof.
  intros S R. unfold read_list, inspect. destruct (fits limit wire) eqn:L.
  - apply fits_exact in L. rewrite (proj1 (read_with_empty_slots _ _ _ _ S R)). tauto.
  - split; [discriminate|]. intros [B _]. apply fits_exact in B. congruence.
Qed.

(** Bind the major number to the protocol's actual framing predicate.
    These are input prefixes, before checking version-specific semantics. *)
Definition framing major w :=
  match major with
  | 1 => exists rp v st reason fs data, RHead rp w v st reason fs data /\ fst v = 1
  | 2 => exists limit h pl rest, HFH2Envelope.extract limit w = HFH2Envelope.Packet h pl rest
  | 3 => exists f rest, HFH3ControlWire.envelope w = Some (f,rest)
  | _ => False
  end.
Theorem major_syntax mine got chosen w :
  ReadAs mine got chosen -> (framing (fst got) w <-> framing (fst chosen) w).
Proof. intros [[_ ->]|[_ [E _]]]; [reflexivity|rewrite E; reflexivity]. Qed.

Inductive hop := ViaProxy | Gateway (client : HFClient.client).
Definition intermediate role lv px q q' r r' :=
  match role with
  | ViaProxy => FwdReq lv px q q' /\ FwdResp lv px (req_method q) r r'
  | Gateway c => GwReq lv px c q q' /\ GwResp lv px (req_method q) r r'
  end.
Theorem both_directions role lv px q q' r r' :
  intermediate role lv px q q' r r' ->
  Inter lv px q q' /\ HopOk lv px remade_resp (rsp_fields r) (rsp_fields r') /\
    Framed (req_method q) (to_resp r').
Proof.
  intros H. assert (P : Inter lv px q q' /\ GwResp lv px (req_method q) r r').
  { destruct role; destruct H as [A B].
    - split; [apply proxy_inter|apply gateway_resp_as_proxy]; auto.
    - destruct A; auto. }
  destruct P as [I [_ O _ F]]. auto.
Qed.

(** A field definition enumerates the occurrences by index, including
    references inside structured fields. Whole-value rules are checked
    independently of the extension parser. *)
Record reference := Ref { spelling : bytes; may_fragment : bool }.
Definition builtin f :=
  if mem (lower (fst f)) uri_fields
  then [Ref (snd f) (bytes_eqb (lower (fst f)) (B "location"))] else [].
Definition entry_ok r :=
  ref_clean (spelling r) = true /\ matches uri_reference (spelling r) /\
  (may_fragment r = false -> u_frag (parse_ref (spelling r)) = None).
Definition refs (additional : field -> list reference) fs :=
  Forall entry_ok (flat_map (fun f => builtin f ++ additional f) fs).
Theorem all_builtin additional fs n v :
  refs additional fs -> In n uri_fields -> In v (field_values n fs) ->
  entry_ok (Ref v (bytes_eqb n (B "location"))).
Proof.
  intros R N V. apply in_map_iff in V as ([k a] & E & I).
  apply filter_In in I as [J B]. apply bytes_eqb_eq in B. cbn in E,B. subst a n.
  apply (proj1 (Forall_forall _ _) R), in_flat_map.
  exists (k,v). split; [exact J|]. apply in_or_app. left.
  unfold builtin. cbn [fst snd]. unfold mem. destruct (existsb _ _) eqn:M; [left;auto|].
  assert (existsb (bytes_eqb (lower k)) uri_fields = true).
  { apply existsb_exists. exists (lower k). split; [exact N|apply bytes_eqb_eq;auto]. }
  congruence.
Qed.
Theorem no_builtin_user additional fs :
  refs additional fs -> CleanRefs fs.
Proof. intros R n v N V. exact (proj1 (all_builtin _ _ _ _ R N V)). Qed.
Theorem restrict_fragment additional fs n v :
  refs additional fs -> In n uri_fields -> In v (field_values n fs) ->
  u_frag (parse_ref v) <> None -> n = B "location".
Proof.
  intros R N V F. destruct (all_builtin _ _ _ _ R N V) as [_ [_ H]].
  destruct (bytes_eqb n (B "location")) eqn:E; [now apply bytes_eqb_eq|].
  exfalso. apply F,H. reflexivity.
Qed.

(** Reference names are ASCII A-labels supplied by the IDNA layer.
    Exact matching is the conservative profile, with the optional
    single complete leftmost wildcard as a separate constructor. *)
Inductive dns_match (host : bytes) : bytes -> Prop :=
| ExactDNS name : lower host = lower name -> dns_match host name
| Wildcard label suffix :
    label <> [] -> suffix <> [] -> ~ In x2e label ->
    lower host = lower (label ++ x2e :: suffix) ->
    dns_match host (x2a::x2e::suffix).
Section Names.
Context {Addr Cert : Type} (W : world Addr Cert).
Variable trusted : Cert -> Prop.
Variable san : Cert -> list refid.
Inductive matches_name : refid -> refid -> Prop :=
| MatchAddress ip : length ip = 4 \/ length ip = 16 -> matches_name (IpId ip) (IpId ip)
| MatchHost h n : dns_match h n -> matches_name (DnsId h) (DnsId n).
Definition validation_contract :=
  forall cert ref, w_valid W cert ref ->
    trusted cert /\ exists name, In name (san cert) /\ matches_name ref name.
Theorem verified_host c o h :
  validation_contract -> Verified W c o -> identity o = Some (DnsId h) ->
  exists k n, ch_cert c = Some k /\ trusted k /\ In (DnsId n) (san k) /\ dns_match h n.
Proof.
  intros V (k & K & i & I & A) E. rewrite E in I. injection I as <-.
  destruct (V _ _ A) as [T [n [N M]]]. inversion M; subst. eauto 7.
Qed.
Theorem verified_address c o ip :
  validation_contract -> Verified W c o -> identity o = Some (IpId ip) ->
  exists k, ch_cert c = Some k /\ trusted k /\ In (IpId ip) (san k).
Proof.
  intros V (k & K & i & I & A) E. rewrite E in I. injection I as <-.
  destruct (V _ _ A) as [T [n [N M]]]. inversion M; subst. eauto.
Qed.
End Names.

Theorem chunk_content rp eof m x r rest conn :
  Resp rp eof m x r rest conn ->
  rsp_kind m (rsp_status r) (rsp_fields r) = KChunks ->
  exists payload, RHead rp x (rsp_version r) (rsp_status r) (rsp_reason r)
      (rsp_fields r) payload /\
    decoded payload = ms_content (response_msg r) /\
    Chunked (rp_base rp) payload (ms_content (response_msg r)) (ms_trailers (response_msg r)) rest.
Proof.
  intros R E. destruct (response_boundary _ _ _ _ _ _ _ R) as [p [H [A _]]].
  rewrite E in A. exists p. split; [exact H|].
  split; [eapply decoded_all; exact A|exact A].
Qed.
Theorem stream_data i fin content charge xs :
  HFH2Message.body (HFH2Frames.project i ((i,HFH2Frames.Payload fin content charge)::xs)) =
  content ++ HFH2Message.body (HFH2Frames.project i xs).
Proof. rewrite HFH2Frames.project_data. reflexivity. Qed.
Theorem quic_data d infos head chunks pl :
  HFH3Frames.step d (HFH3Frames.Content infos head chunks) (HFH3Frames.Data pl) =
    Some (HFH3Frames.Content infos head (chunks ++ [pl])) /\
  concat (chunks ++ [pl]) = concat chunks ++ pl.
Proof. split; [reflexivity|rewrite concat_app;cbn;rewrite app_nil_r;reflexivity]. Qed.

Inductive purpose := NoContent | ResetView | ErrorDetail | Ordinary.
Definition classify_content m st :=
  if bodiless m st then NoContent else if st =? 205 then ResetView
  else if (400 <=? st) && (st <? 600) then ErrorDetail else Ordinary.
Definition includes_content m st := classify_content m st <> NoContent.
Theorem message_content m st :
  includes_content m st <-> bodiless m st = false.
Proof.
  unfold includes_content,classify_content. destruct (bodiless m st), (st =? 205), ((400 <=? st) && (st <? 600));
    intuition congruence.
Qed.
Theorem empty_reset :
  includes_content s_GET 205 /\ ~HasContent s_GET 205 /\
  forall r, Framed s_GET r -> status r = 205 -> rbody r = [].
Proof.
  split; [apply message_content;reflexivity|].
  split; [intros [_ N];contradiction|]. intros r F E. apply (fr_empty _ _ F); auto.
Qed.
Theorem ordinary_error m r :
  400 <= status r < 600 -> bodiless m (status r) = false ->
  classify_content m (status r) = ErrorDetail /\ includes_content m (status r).
Proof.
  intros [L H] B. split; [|apply message_content;auto].
  unfold classify_content. rewrite B, (proj2 (Nat.eqb_neq (status r) 205) ltac:(lia)),
    (proj2 (Nat.leb_le _ _) L),(proj2 (Nat.ltb_lt _ _) H). reflexivity.
Qed.

(** RFC 1951 §3.2.5 and RFC 1952 §§2.3.1, 8. The block reader supplies
    LZ77 symbols from literals, stored blocks and Huffman-coded blocks.
    Overlap is resolved one byte at a time. *)
Inductive symbol := Literal (b : byte) | Back (distance count : nat).
Inductive copy (distance : nat) : nat -> bytes -> bytes -> Prop :=
| Copied xs : copy distance 0 xs xs
| One n xs b ys : nth_error xs (length xs - distance) = Some b ->
    copy distance n (xs ++ [b]) ys -> copy distance (S n) xs ys.
Inductive expand : bytes -> list symbol -> bytes -> Prop :=
| Finish xs : expand xs [] xs
| Emit xs b rest ys : expand (xs ++ [b]) rest ys -> expand xs (Literal b::rest) ys
| Repeat xs d n mid rest ys :
    1 <= d <= length xs -> (N.of_nat d <= 32768)%N -> 3 <= n <= 258 ->
    copy d n xs mid -> expand mid rest ys -> expand xs (Back d n::rest) ys.
Theorem distance_in_history xs d n rest ys :
  expand xs (Back d n::rest) ys -> 1 <= d <= length xs /\ 3 <= n <= 258.
Proof. inversion 1; auto. Qed.
Example overlapping :
  expand [] [Literal x61; Back 1 3] [x61;x61;x61;x61].
Proof.
  apply Emit. eapply Repeat with (mid:=[x61;x61;x61;x61]);
    [cbn;lia|reflexivity || vm_compute;discriminate|lia| |constructor].
  eapply One; [reflexivity|]. eapply One; [reflexivity|].
  eapply One; [reflexivity|constructor].
Qed.
Definition crc_bit (x : N) :=
  N.lxor (N.shiftr x 1) (if N.odd x then 3988292384%N else 0%N).
Definition crc_octet x b := Nat.iter 8 crc_bit (N.lxor x (N.of_nat (bnat b))).
Definition crc32 data := N.lxor (fold_left crc_octet data 4294967295%N) 4294967295%N.
Example crc_check : crc32 (B "123456789") = 3421780262%N.
Proof. vm_compute. reflexivity. Qed.
Definition le32 a b c d :=
  (N.of_nat (bnat a) + 256 * (N.of_nat (bnat b) + 256 * (N.of_nat (bnat c) +
    256 * N.of_nat (bnat d))))%N.
Definition trailer data a b c d e f g h :=
  le32 a b c d = crc32 data /\ le32 e f g h = N.modulo (N.of_nat (length data)) 4294967296.
Definition member (extra_header : bytes -> Prop) (symbols : bytes -> list symbol -> Prop)
    plain wire :=
  exists hdr blocks tokens a b c d e f g h,
    extra_header hdr /\ symbols blocks tokens /\ expand [] tokens plain /\
    trailer plain a b c d e f g h /\
    wire = [x1f;x8b;x08] ++ hdr ++ blocks ++ [a;b;c;d;e;f;g;h].
Inductive members header blocks : bytes -> bytes -> Prop :=
| Single data wire : member header blocks data wire -> members header blocks data wire
| Multiple data wire more tail :
    member header blocks data wire -> members header blocks more tail ->
    members header blocks (data ++ more) (wire ++ tail).
Theorem gzip_checked C f header blocks data wire :
  StandardCodings C f ->
  (forall d w, gzipFile f d w -> members header blocks d w) ->
  cd_enc C (B "gzip") data wire ->
  members header blocks data wire /\ cd_dec C (B "gzip") wire = Some data.
Proof.
  intros [_ _ G L] P E. split; [apply P,G,E|eapply L;exact E].
Qed.

Section Guard.
Context {Peer Answer : Type} (spec : interpretation (Peer:=Peer) (Answer:=Answer)).
Variable peer : Peer.
Variable run : bytes -> action (Answer:=Answer).
Variable limit : nat.
Definition guarded w := if fits limit w then run w else Reject.
Theorem defensive_bound :
  (forall w, length w <= limit -> respond spec peer w (run w)) ->
  (forall w, limit < length w -> respond spec peer w Reject) ->
  defensive Should spec peer (fun w a => a = guarded w /\ (a <> Reject -> length w <= limit)).
Proof.
  intros R F _ w. exists (guarded w). unfold guarded.
  destruct (fits limit w) eqn:B.
  - apply fits_exact in B. auto.
  - assert (L : limit < length w).
    { apply Nat.nle_gt. intros K. apply fits_exact in K. congruence. }
    split; [apply F;auto|intuition].
Qed.
End Guard.
Definition covers (occurs : field -> reference -> Prop) additional :=
  forall f r, occurs f r -> In r (builtin f ++ additional f).
Theorem extension_occurrence occurs additional fs f r :
  covers occurs additional -> refs additional fs -> In f fs -> occurs f r ->
  ref_clean (spelling r) = true /\
  (u_frag (parse_ref (spelling r)) <> None -> may_fragment r = true).
Proof.
  intros C R I O.
  assert (E : entry_ok r).
  { apply (proj1 (Forall_forall _ _) R). apply in_flat_map. exists f; split; [exact I|apply C;auto]. }
  destruct E as [A [_ B]]. split; auto. destruct (may_fragment r); intuition congruence.
Qed.
