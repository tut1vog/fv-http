(** * The independent parser: what it serves, and what inference says of it (BL03–BL06)

    - BL03 [Required], [ser]: a service language stated without the
      parser (HTTP/1.1, no CONNECT, valid target and fields, one valid
      Host, no Transfer-Encoding, content framed by Content-Length) and
      its wire form.
    - BL04 [service_complete]: the functional lower bound,
      [Required ⊆ A(indep)], with the request read being the one
      described; [service_sandwich]: and [A(indep) ⊆ A(b)] for every
      [b]; [required_witnesses]: a GET and a POST with content.
    - BL05 [indep_cand], [indep_upper_rep], [indep_least_upper],
      [indep_sound_plus]: the probe answers of [indep] are those of
      [strict], which is its least upper approximation.
    - BL06 [indep_inferred]: the executable inference on [indep]'s answers
      decodes to a profile acceptance-equivalent to [strict]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Infer Candidates InferenceValidation InferResult Coverage
  ProfileEquiv BehaviourOrder Approximation BestApprox ImplContract IndepParser.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** BL03: the service language, stated without the parser *)

Definition no_crlf (u : bytes) : bool := forallb (fun b => negb (byte_eqb b CR) && negb (byte_eqb b LF)) u.
Definition no_byte (c : byte) (u : bytes) : bool := forallb (fun b => negb (byte_eqb b c)) u.
Definition s_http11 : bytes := [x48; x54; x54; x50; x2f; x31; x2e; x31].  (* "HTTP/1.1" *)

Record SvcReq := mkSvc { sv_method : bytes; sv_target : bytes; sv_fields : list field; sv_body : bytes }.

(** A field line is sent as [name ": " value CRLF]: a non-empty token name
    without CR, LF or ':'; a value without CR or LF, already trimmed,
    whose line rest [" " value] is valid. *)
Definition field_svc (f : field) : bool :=
  negb (is_nil (fst f)) && matchb field_name (fst f) && no_crlf (fst f) && no_byte COLON (fst f) &&
  matchb field_line_rest (SP :: snd f) && no_crlf (snd f) && bytes_eqb (trim (snd f)) (snd f).

Definition digits (v : bytes) : bool := negb (is_nil v) && forallb is_digit_s v.

(** No content and no Content-Length, or one Content-Length line giving
    the length of the content. *)
Definition length_svc (fs : list field) (body : bytes) : bool :=
  match field_values s_content_length fs with
  | [] => is_nil body
  | [v] => digits v && matchb content_length v && (decimal_value v =? length body)
  | _ => false
  end.

(** The requests the service must take: HTTP/1.1, any method but CONNECT,
    a valid target, valid fields with one valid Host, no Transfer-Encoding,
    content framed by Content-Length. *)
Definition Required (q : SvcReq) : bool :=
  matchb method_r (sv_method q) && no_crlf (sv_method q) && no_byte SP (sv_method q) &&
  negb (bytes_eqb (sv_method q) s_CONNECT) &&
  matchb request_target (sv_target q) && no_crlf (sv_target q) && no_byte SP (sv_target q) &&
  target_ok strict (sv_method q) (sv_target q) &&
  forallb field_svc (sv_fields q) && host_ok 1 (sv_fields q) && conn_noctl (sv_fields q) &&
  is_nil_list (field_values s_transfer_encoding (sv_fields q)) && length_svc (sv_fields q) (sv_body q).

Definition ser_field (f : field) : bytes := fst f ++ COLON :: SP :: snd f ++ [CR; LF].

Definition ser (q : SvcReq) : bytes :=
  sv_method q ++ SP :: sv_target q ++ SP :: s_http11 ++ [CR; LF] ++
  concat (map ser_field (sv_fields q)) ++ [CR; LF] ++ sv_body q.

Definition svc_request (q : SvcReq) : request := mkRequest (sv_method q) (sv_target q) (1, 1) (sv_fields q) (sv_body q) [].

(** ** BL04: the functional lower bound *)

Lemma no_crlf_split u : no_crlf u = true ->
  forallb (fun b => negb (byte_eqb b LF)) u = true /\ forallb (fun b => negb (byte_eqb b CR)) u = true.
Proof.
  unfold no_crlf. rewrite !forallb_forall. intros H. split; intros b Hb; specialize (H b Hb);
  apply andb_true_iff in H as [H1 H2]; assumption.
Qed.

Lemma split_at_of c u z : no_byte c u = true -> split_at c (u ++ c :: z) = Some (u, z).
Proof.
  induction u as [|b u IH]; intros H; cbn in H |- *.
  - rewrite (proj2 (byte_eqb_eq c c) eq_refl). reflexivity.
  - apply andb_true_iff in H as [Hb H]. apply negb_true_iff in Hb. rewrite Hb, (IH H). reflexivity.
Qed.

Lemma trim_sp v : trim (SP :: v) = trim v.
Proof. reflexivity. Qed.

Lemma fields_complete fs : forall z f, forallb field_svc fs = true -> length fs < f ->
  fields_loop f (concat (map ser_field fs) ++ CR :: LF :: z) = Ok3 (fs, z).
Proof.
  induction fs as [|[n v] fs IH]; intros z f H Lf; destruct f as [|f]; try (cbn in Lf; lia).
  - reflexivity.
  - cbn [forallb] in H. apply andb_true_iff in H as [Hf H]. unfold field_svc in Hf. cbn [fst snd] in Hf.
    repeat match goal with Hf : _ && _ = true |- _ => apply andb_true_iff in Hf as [Hf ?] end.
    rename Hf into Nn.
    match goal with
    | Hn : matchb field_name n = true, Hcn : no_crlf n = true, Hco : no_byte COLON n = true,
      Hr : matchb field_line_rest (SP :: v) = true, Hcv : no_crlf v = true, Ht : bytes_eqb (trim v) v = true |- _ =>
      rename Hn into Mn; rename Hcn into Cn; rename Hco into Co; rename Hr into Mr; rename Hcv into Cv; rename Ht into Tv
    end.
    set (l := n ++ COLON :: SP :: v).
    assert (Ex : concat (map ser_field (@cons field (n, v) fs)) ++ CR :: LF :: z =
                 l ++ CR :: LF :: (concat (map ser_field fs) ++ CR :: LF :: z)).
    { unfold l. cbn [map concat]. unfold ser_field at 1. cbn [fst snd]. do 4 (try rewrite <- !app_assoc; cbn [app]). reflexivity. }
    rewrite Ex.
    destruct (no_crlf_split n Cn) as [Ln Rn]. destruct (no_crlf_split v Cv) as [Lv Rv].
    cbn [fields_loop]. rewrite get_line_of.
    2: { unfold l. rewrite forallb_app, Ln. cbn. exact Lv. }
    2: { unfold l. rewrite forallb_app, Rn. cbn. exact Rv. }
    destruct n as [|b n]; [discriminate Nn|]. unfold l. cbn [app].
    assert (Sp : split_at COLON (b :: n ++ COLON :: SP :: v) = Some (b :: n, SP :: v)) by exact (split_at_of COLON (b :: n) (SP :: v) Co).
    rewrite Sp, Mn, Mr. cbn [andb].
    rewrite (IH z f H ltac:(cbn in Lf; lia)). rewrite trim_sp, (proj1 (bytes_eqb_eq _ _) Tv). reflexivity.
Qed.

Lemma length_ser_fields fs : length fs <= length (concat (map ser_field fs)).
Proof.
  induction fs as [|f fs IH]; [cbn; lia|]. cbn [map concat]. rewrite length_app.
  assert (1 <= length (ser_field f)) by (unfold ser_field; rewrite length_app; cbn [length]; lia).
  cbn [length]. lia.
Qed.

Theorem service_complete q rest : Required q = true ->
  indep (ser q ++ rest) = OAccept (svc_request q) rest (negb (persistent 1 (sv_fields q))).
Proof.
  destruct q as [m t fs body]. unfold Required. cbn [sv_method sv_target sv_fields sv_body].
  intros H. repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [H ?] end.
  rename H into Mm.
  match goal with
  | H1 : no_crlf m = true, H2 : no_byte SP m = true, H3 : negb (bytes_eqb m s_CONNECT) = true,
    H4 : matchb request_target t = true, H5 : no_crlf t = true, H6 : no_byte SP t = true,
    H7 : target_ok strict m t = true, H8 : forallb field_svc fs = true, H9 : host_ok 1 fs = true,
    H10 : conn_noctl fs = true, H11 : is_nil_list (field_values s_transfer_encoding fs) = true,
    H12 : length_svc fs body = true |- _ =>
    rename H1 into Cm, H2 into Sm, H3 into Nc, H4 into Mt, H5 into Ct, H6 into St, H7 into Tg, H8 into Fs,
      H9 into Ho, H10 into Cc, H11 into Te, H12 into Ls
  end.
  unfold ser, indep, head3. cbn [sv_method sv_target sv_fields sv_body].
  set (fz := concat (map ser_field fs) ++ [CR; LF] ++ body ++ rest).
  replace ((m ++ SP :: t ++ SP :: s_http11 ++ [CR; LF] ++ concat (map ser_field fs) ++ [CR; LF] ++ body) ++ rest)
    with ((m ++ SP :: t ++ SP :: s_http11) ++ CR :: LF :: fz)
    by (unfold fz; do 4 (try rewrite <- !app_assoc; cbn [app]); reflexivity).
  destruct (no_crlf_split m Cm) as [Lm Rm]. destruct (no_crlf_split t Ct) as [Lt Rt].
  rewrite get_line_of.
  2: { rewrite forallb_app, Lm. cbn. rewrite forallb_app, Lt. reflexivity. }
  2: { rewrite forallb_app, Rm. cbn. rewrite forallb_app, Rt. reflexivity. }
  unfold parse_rl. rewrite (split_at_of SP m _ Sm), (split_at_of SP t _ St), Mm, Mt.
  replace (matchb HTTP_version s_http11) with true by (vm_compute; reflexivity).
  cbn [andb].
  replace (fields_loop (S (length fz)) fz) with (Ok3 (A := list field * bytes) (fs, body ++ rest)).
  2: { symmetry. unfold fz. cbn [app]. apply fields_complete; [exact Fs|].
       pose proof (length_ser_fields fs). rewrite length_app. lia. }
  replace (version_of s_http11) with (1, 1) by (vm_compute; reflexivity).
  rewrite Tg, Ho, Cc. cbn [Nat.eqb andb].
  unfold body3. apply negb_true_iff in Nc. rewrite Nc, !lookup_fv.
  destruct (field_values s_transfer_encoding fs); [|discriminate Te].
  unfold length_svc in Ls. destruct (field_values s_content_length fs) as [|v [|v' vs]]; try discriminate Ls.
  - destruct body; [|discriminate Ls]. reflexivity.
  - unfold digits in Ls. fold (all_digits v) in Ls.
    destruct (all_digits v && matchb content_length v); [|discriminate Ls]. cbn [andb] in Ls. apply Nat.eqb_eq in Ls.
    rewrite Ls. replace (length body <=? length (body ++ rest)) with true
      by (symmetry; apply Nat.leb_le; rewrite length_app; lia).
    rewrite firstn_app, skipn_app, Nat.sub_diag, firstn_all, skipn_all. cbn. rewrite app_nil_r. reflexivity.
Qed.

(** The sandwich: the service language is accepted, and everything
    accepted is a strict request. *)
Theorem service_sandwich q b : Required q = true ->
  acc (indep (ser q)) = true /\ facc b (ser q) = true.
Proof.
  intros H. assert (A : acc (indep (ser q)) = true).
  { pose proof (service_complete q [] H) as E. rewrite app_nil_r in E. rewrite E. reflexivity. }
  split; [exact A|exact (contract_accept_cov indep b (indep_contract b) _ A)].
Qed.

Local Open Scope string_scope.
Definition q_get : SvcReq := mkSvc (IndepParser.s2b "GET") (IndepParser.s2b "/") [(IndepParser.s2b "Host", IndepParser.s2b "a")] [].
Definition q_post : SvcReq :=
  mkSvc (IndepParser.s2b "POST") (IndepParser.s2b "/u")
        [(IndepParser.s2b "Host", IndepParser.s2b "a"); (IndepParser.s2b "Content-Length", IndepParser.s2b "5")]
        (IndepParser.s2b "hello").

Theorem required_witnesses : Required q_get = true /\ Required q_post = true.
Proof. split; vm_compute; reflexivity. Qed.

(** ** BL05: the inference side, for the same implementation *)

Lemma strict_probes k : k < 24 -> pform k strict = false.
Proof. intros H. do 24 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.

Lemma indep_probes k : k < 24 -> oracle_of indep (probe_at k) = false.
Proof.
  intros H. unfold oracle_of. destruct (acc (indep (probe_at k))) eqn:A; [|reflexivity].
  pose proof (contract_accept_cov indep strict (indep_contract strict) _ A) as F.
  rewrite probe_formula, strict_probes in F by exact H. discriminate.
Qed.

(** The 24 probe answers of [indep] are those of [strict]: [strict] is a
    candidate. *)
Theorem indep_cand : Cand semA Hall (E_box (oracle_of indep)) strict.
Proof. apply cand_box. intros k Hk. rewrite indep_probes, strict_probes by exact Hk. reflexivity. Qed.

Theorem indep_upper_rep : UpperRepresented indep.
Proof. exact (proj1 (contract_upper_rep indep strict strict (indep_contract strict) indep_cand (accept_le_refl strict))). Qed.

Theorem indep_least_upper : LeastUpper indep strict.
Proof. apply candidate_upper_is_least; [exact indep_cand|exact (contract_accept_cov indep strict (indep_contract strict))]. Qed.

Theorem indep_sound_plus : SoundPlus indep.
Proof. exact (contract_sound_plus indep strict strict (indep_contract strict) indep_cand (accept_le_refl strict)). Qed.

(** ** BL06: the executable inference on [indep]'s answers returns a
    summary whose profile is, up to acceptance, the [strict] that the
    source-level proof gives. *)
Theorem indep_inferred :
  exists s, infer_r (oracle_of indep) = IConsistent s /\ LeastUpper indep (InferResult.decode s) /\
            acc_equiv (InferResult.decode s) strict.
Proof.
  destruct (least_upper_computed indep indep_upper_rep) as (s & E & L). exists s.
  split; [exact E|split; [exact L|exact (least_upper_unique indep _ _ L indep_least_upper)]].
Qed.
