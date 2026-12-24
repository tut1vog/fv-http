(** * HF-I-A, the corrected definitions (HF-D1 to HF-D11)

    HF-I-A found four places where [Conditional] and [CacheMore] left
    RFC 9110.  HF-F02 corrected them there.  This file keeps, for each,
    the old reading as a local definition (HISTORY ONLY: nothing else may
    use it), the request on which it went wrong, and the proof that the
    corrected public definition agrees with the protocol relation on that
    request.  The general statements are
    [Conditional.ims_ignored_with_inm_field] (D1),
    [Conditional.ir_weak_date_false] (D2),
    [CacheMore.cache_if_range_no_lm] (D3),
    [Conditional.no_range_without_base] and
    [AuditFixes.range_only_on_200] (D4).

    HF-I-D found two more: a multipart 206 with any boundary at all, the
    empty one included ([HFProcessing.boundary_ok], D5), and a date in the
    If-Range of a cache that holds a weak entity tag
    ([CacheMore.validation_if_range_strong], D6).  HF-II-A found one: the
    Host a proxy writes for a target of another scheme than http and
    https ([HFProxy.host_set], D7); and corrected how HF-I-D read Via
    ([HFVia], D8).  HF-II-B found three: a blank Allow
    ([H1Ser.no_empty_elems], D9), trailer fields a proxy made up
    ([HFProxy.TrailersOk], D10), and the Date a server adds when it
    writes ([HFReceive.Writes], D11). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Cache CacheMore Origin AuditFixes
  HFContext HFConditional HFProcessing Proxy ClientReq HFVia HFProxy HFVia HFSyntax HFMedia.
Import ListNotations.

(** ** The old readings *)

(** An invalid If-None-Match was read as an absent one. *)
Definition old_inm (fs : list field) : option (option (list etag)) :=
  match field_values s_if_none_match fs with [] => None | vs => etag_list vs end.
Definition old_parse_conds (y : nat) (fs : list field) : conds :=
  let c := parse_conds y fs in mkConds (c_im c) (c_ius c) (old_inm fs) (c_ims c) (c_ir c) (c_range c).

(** If-Range compared every date, as if it were a strong validator. *)
Definition old_rep (r : rep) : rep := mkRep (r_exists r) (r_etag r) (r_lm r) true.

(** Preconditions that are not evaluated left Range to be honored. *)
Definition old_not_evaluated (m : bytes) (fs : list field) : pre :=
  PProceed (bytes_eqb m s_GET && negb (is_nil_list (field_values s_range fs))).

(** ** HF-D1: If-None-Match present but not a valid list, together with
    If-Modified-Since.  §13.1.3 has the date ignored. *)
Definition q_inm : request := mkq s_GET [(s_if_none_match, [x61]); (s_if_modified_since, d1)].

Theorem hf_d1 :
  eval_pre s_GET (ex_rep true) (old_parse_conds 2020 (req_fields q_inm)) = PNotModified /\
  (forall lv r, ~ Processing lv (ex_ctx true false) q_inm (ONotModified r)) /\
  precondition true true 2020 s_GET (req_fields q_inm) (ex_rep true) = PProceed false.
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
  intros lv r H. apply allowed_304 in H as (_ & _ & _ & _ & [[_ F]|[N _]]); [|apply N; discriminate].
  destruct F as [[F _]|(l & e & t & F & _)]; vm_compute in F; discriminate.
Qed.

(** ** HF-D2: a date in If-Range that is not a strong validator makes the
    condition false (§13.1.5). *)
Definition q_ird : request := mkq s_GET [range01; (s_if_range, d1)].

Theorem hf_d2 :
  eval_pre s_GET (old_rep (ex_rep false)) (parse_conds 2020 (req_fields q_ird)) = PProceed true /\
  (forall lv r, ~ Processing lv (ex_ctx false false) q_ird (OPartial r)) /\
  precondition true true 2020 s_GET (req_fields q_ird) (ex_rep false) = PProceed false /\
  precondition true true 2020 s_GET (req_fields q_ird) (ex_rep true) = PProceed true.
Proof.
  split; [vm_compute; reflexivity|]. split; [|split; vm_compute; reflexivity].
  intros lv r H. apply allowed_206 in H as (_ & _ & (_ & _ & I) & _).
  destruct (I ltac:(discriminate)) as (v & E & [(t & e & F & _)|(_ & d & _ & F & _)]); [|discriminate].
  injection E as <-. vm_compute in F. discriminate.
Qed.

(** ** HF-D3: a stored response without Last-Modified.  Its Date stands in
    for If-Modified-Since (RFC 9111 §4.3.2), not for If-Range. *)
Definition ex_cfg : cache_cfg := mkCfg true true false false 2020 0 true false false None.
Definition ex_st : stored :=
  mkSt [x75] s_GET [] 200 [(s_date, d1); (s_cache_control, d_max_age ++ [x3d; x39; x39])] t1 t1.

Theorem hf_d3 :
  cache_role ex_cfg t1 [x75] q_ird ex_st = RCacheHit /\
  eval_pre s_GET (old_rep (stored_rep ex_cfg false ex_st)) (cache_conds ex_cfg (req_fields q_ird)) = PProceed true /\
  (forall lv sc r, ~ Processing lv (cache_ctx ex_cfg t1 [x75] q_ird ex_st abc sc []) q_ird (OPartial r)) /\
  (forall sc, cache_range ex_cfg sc s_GET (req_fields q_ird) ex_st = false).
Proof.
  split; [lazy; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [|intros []; vm_compute; reflexivity].
  intros lv sc r H. apply allowed_206 in H as (_ & _ & (_ & _ & I) & _).
  destruct (I ltac:(discriminate)) as (v & E & [(t & e & F & _)|(_ & d & _ & F & _)]).
  - injection E as <-. vm_compute in F. discriminate.
  - change (cache_lm_strong ex_cfg sc ex_st = true) in F. destruct sc; vm_compute in F; discriminate.
Qed.

(** ** HF-D4: Range counts only where the answer would be 200 (§14.2);
    here it is 404. *)
Theorem hf_d4 :
  let x := origin_ctx 2020 404 (ex_rep true) false true (mkResp 404 [] []) abc in
  old_not_evaluated s_GET (req_fields q_range) = PProceed true /\
  (forall lv r, ~ Processing lv x q_range (OPartial r)) /\ (forall lv r, ~ Processing lv x q_range (OUnsat r)) /\
  precondition true (pre_ok x) 2020 s_GET (req_fields q_range) (ex_rep true) = PProceed false.
Proof.
  cbv zeta. split; [vm_compute; reflexivity|]. split; [|split; [|vm_compute; reflexivity]];
  intros lv r H; [apply allowed_206 in H as (_ & (_ & A & _) & _)|apply allowed_416 in H as (_ & (_ & A & _) & _)];
    discriminate.
Qed.

(** ** HF-D5: a boundary has 1 to 70 characters and occurs in no part
    (§14.6, RFC 2046 §5.1.1).  The old reference algorithm took any. *)
Definition range_two : field := (s_range, [x62; x79; x74; x65; x73; x3d; x30; x2d; x30; x2c; x32; x2d; x32]).
Definition q_two : request := mkq s_GET [range_two].
Definition old_partial : resp := mkResp 206 [(s_Content_Type, s_multipart)] (multipart_body [] None abc [(0, 0); (2, 2)]).

Theorem hf_d5 :
  let x := origin_ctx 2020 200 (ex_rep true) false true (mkResp 200 [] abc) abc in
  resp206 x q_two [] (mkResp 200 [] abc) [(0, 0); (2, 2)] = old_partial /\
  (forall lv, ~ Processing lv x q_two (OPartial old_partial)) /\
  exec x q_two [] (mkResp 200 [] abc) = OPerform (mkResp 200 [] abc) /\
  exists r, exec x q_two [x42] (mkResp 200 [] abc) = OPartial r.
Proof.
  cbv zeta. split; [vm_compute; reflexivity|]. split; [|split; [vm_compute; reflexivity|eexists; vm_compute; reflexivity]].
  intros lv H. apply allowed_206 in H as (_ & _ & _ & _ & _ & _ & l & parts & multi & base & _ & G).
  destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G). destruct multi.
  - destruct G as (_ & v & m & bnd & ts & C & M & (_ & _ & P) & (BO & _) & _). change (field_values s_content_type (rfields old_partial)) with [s_multipart] in C. injection C as <-.
    apply media_read in M. vm_compute in M. injection M as <-. vm_compute in P. injection P as <-. destruct BO as [L _]. cbn in L. lia.
  - destruct G as (a & z & _ & _ & C & _). change (field_values s_content_range (rfields old_partial)) with (@nil bytes) in C.
    destruct C as [C|[_ C]]; discriminate C.
Qed.

(** ** HF-D6: If-Range with a date only when the client has no entity tag
    at all (§13.1.5); a weak one counts. *)
Definition old_validation (st : stored) : list field :=
  let tags := firstn 1 (filter strong_tag (field_values s_etag (s_resp st))) in
  map (fun v => (s_if_range, v)) tags ++
  (if is_nil_list tags then map (fun v => (s_if_range, v)) (firstn 1 (field_values s_last_modified (s_resp st))) else []).
Definition ex_weak : stored := mkSt [x75] s_GET [] 200 [(s_etag, [x57; x2f; x22; x31; x22]); (s_last_modified, d1)] t1 t1.

Theorem hf_d6 : old_validation ex_weak = [(s_if_range, d1)] /\ stored_etag ex_weak = Some (mkEtag true [x31]) /\
  validation_fields true ex_weak = [].
Proof. split; [|split]; vm_compute; reflexivity. Qed.

(** ** HF-D7: the Host a proxy writes is the host and port of the target,
    whatever the scheme (RFC 9112 §3.2.2), without userinfo (§3.2).
    [Proxy.host_rewrite] knows http and https only, and keeps userinfo. *)
Theorem hf_d7 :
  let q t := mkRequest s_GET t (1, 1) [(s_Host, [x62])] [] [] in
  let ftp := q [x66; x74; x70; x3a; x2f; x2f; x61; x2f] in                      (* ftp://a/ *)
  let user := q [x68; x74; x74; x70; x3a; x2f; x2f; x75; x40; x61; x2f] in      (* http://u@a/ *)
  let host q := field_values s_host (req_fields q) in
  host (host_rewrite ftp) = [[x62]] /\ host (host_rewrite user) = [[x75; x40; x61]] /\
  host (host_set ftp) = [[x61]] /\ host (host_set user) = [[x61]] /\
  forall lv px q', FwdReq lv px ftp q' \/ FwdReq lv px user q' -> host q' = [[x61]].
Proof.
  cbv zeta. do 4 (split; [vm_compute; reflexivity|]). intros lv px q' [F|F]; apply (fq_host _ _ _ _ F); vm_compute; reflexivity.
Qed.

(** ** HF-D8: a member of Via may hold white space of any length, tabs and
    a comment with commas (RFC 9110 §5.6.3, §5.6.5, §7.6.3).  HF-I-D split
    Via as any other list, and ended received-protocol at a space only. *)
Definition old_via_proto (e : bytes) : bytes := match split_first SP e with Some (p, _) => p | None => e end.
Theorem hf_d8 :
  let p := [x31; x2e; x31] in let b := [x61] in let c := [x28; x78; COMMA; x79; x29] in   (* 1.1, a, "(x,y)" *)
  let e := p ++ [HTAB; SP] ++ b ++ [SP] ++ c in
  ViaMember p b (Some c) e /\ length (list_elems [e]) = 2 /\ old_via_proto e <> p /\
  via_elems [e] = [e] /\ via_proto e = p /\ via_rcv e = Some b /\ via_comment e = Some c.
Proof.
  cbv zeta. split; [|split; [vm_compute; reflexivity|split; [vm_compute; discriminate|repeat split; vm_compute; reflexivity]]].
  apply (VM_comment _ _ [HTAB; SP] [SP]); try (apply matchb_spec; vm_compute; reflexivity).
  exists [x78; COMMA; x79]. split; [|reflexivity]. repeat (apply In_text; [apply matchb_spec; vm_compute; reflexivity|]). constructor.
Qed.

From FvHttp Require Import LastHop RSer Response Server HFStatus HFMethod HFExchange HFClient HFTurn HFCheck HFReceive HFGenerate.

(** ** HF-D9: a list may have no element at all (RFC 9110 §5.6.1.1), so
    one blank Allow is legal (§10.2.1: the resource allows no method).
    [H1Ser.no_empty_elems] took the blank line for an empty element. *)
Definition s_allow : bytes := [x61; x6c; x6c; x6f; x77].
Definition old_no_empty_elems (fs : list field) : bool :=
  forallb (fun f => negb (existsb (bytes_eqb (lower (fst f))) sl_list_names) || full_line (snd f)) fs.
Theorem hf_d9 :
  let blank := (s_allow, []) in let get := (s_allow, s_GET) in
  old_no_empty_elems [blank] = false /\ no_empty_elems [blank] = true /\
  (* beside another line it would be an empty element of the combined value *)
  no_empty_elems [get; blank] = false /\ no_empty_elems [(s_allow, s_GET ++ [COMMA])] = false /\
  (* 1#element *)
  no_empty_elems [(sl_accept_ranges, [])] = false /\
  one_ok (mkRequest s_GET [x2f] (1, 1) [(s_Host, [x61])] [] []) (write s_GET (mkResp 405 [blank] note)) = true.
Proof. cbv zeta. repeat split; vm_compute; reflexivity. Qed.

(** ** HF-D10: a proxy does not make up trailer fields (RFC 9110 §7.6.1,
    §7.7).  Before, [FwdReq] and [FwdResp] did not mention the section,
    so any field could appear in it. *)
Definition with_trailer (f : field) (r : response) : response :=
  mkResponse (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r) (rsp_body r) [f].
Theorem hf_d10 lv px m r r' v : px_blocks px s_etag = false -> rsp_trailers r = [] -> ~ FwdResp lv px m r (with_trailer (s_etag, v) r').
Proof. intros B T F. destruct (fr_trailers _ _ _ _ _ F s_etag B) as [E|[E _]]; [|rewrite T in E]; discriminate E. Qed.

(** ** HF-D11: the server that writes the answer may add the Date
    (RFC 9110 §6.6.1).  Before, [Writes] kept every field but
    Content-Length as the application left it. *)
Definition old_Writes (r : resp) (w : response) : Prop :=
  forall n, n <> s_content_length -> field_values n (rsp_fields w) = field_values n (rfields r).
Theorem hf_d11 a b : ClockOk (Clock a b) -> let r := mkResp 404 [] note in let k := Clock a b in let w := write_stamped k s_GET r in
  Writes r w /\ OriginDate Should k 404 (rsp_fields w) /\ ~ old_Writes r w /\ forall w', old_Writes r w' -> ~ OriginDate Must k 404 (rsp_fields w').
Proof.
  intros K r k w. assert (D : OriginDate Should k 404 (rsp_fields w)) by exact (stamp_ok k 404 (rsp_fields (write s_GET r)) K eq_refl).
  assert (N : forall lv w', old_Writes r w' -> ~ OriginDate lv k 404 (rsp_fields w')).
  { intros lv w' O F. apply (od_must _ _ _ _ F ltac:(discriminate) ltac:(lia)). exact (O s_date ltac:(discriminate)). }
  split; [apply stamped_writes; reflexivity|]. split; [exact D|]. split; [intros O; exact (N _ _ O D)|exact (N Must)].
Qed.

(** ** HF-D12: a multipart body in another layout of the grammar (§14.6,
    RFC 2046 §5.1.1): a quoted boundary, a preamble, padding, part fields
    in another order and spelling, an epilogue.  Only [s_multipart] with a
    plain boundary and one fixed layout was a 206 with several parts. *)
Section D12.
Definition d12_type : bytes := s_multipart ++ [x22; x61; x20; x62; x22].                       (* boundary="a b" *)
Definition d12_part (p : nat * nat) (v : bytes) : bytes := crlf ++ map (fun b => if byte_eqb b x43 then x63 else b) s_Content_Range ++ [x3a; HTAB] ++ content_range (CRSat (fst p) (snd p) 3) ++ [SP] ++ crlf ++ crlf ++ v.
Definition d12_bnd : bytes := [x61; x20; x62].
Definition d12_body : bytes := [x68; x69] ++ delimiter d12_bnd ++ [SP] ++ d12_part (0, 0) [x61] ++ delimiter d12_bnd ++ d12_part (2, 2) [x63] ++ delimiter d12_bnd ++ [x2d; x2d] ++ crlf ++ [x7a].
Theorem hf_d12 : let r := mkResp 206 [(s_Content_Type, d12_type)] d12_body in
  Holds206 r [(0, [x61]); (2, [x63])] /\ (forall l, Holds206 r l -> l = [(0, [x61]); (2, [x63])]) /\ (forall bnd, forallb bchar bnd = true -> d12_type <> s_multipart ++ bnd).
Proof.
  cbv zeta. assert (H : Holds206 (mkResp 206 [(s_Content_Type, d12_type)] d12_body) [(0, [x61]); (2, [x63])]).
  { split; [reflexivity|]. right. split; [reflexivity|].
    exists d12_type, (mkMedia (firstn 9 s_multipart) (firstn 10 (skipn 10 s_multipart)) [(s_boundary, d12_bnd)]), d12_bnd, [d12_part (0, 0) [x61]; d12_part (2, 2) [x63]],
      [mkPart [(map (fun b => if byte_eqb b x43 then x63 else b) s_Content_Range, content_range (CRSat 0 0 3))] [x61]; mkPart [(map (fun b => if byte_eqb b x43 then x63 else b) s_Content_Range, content_range (CRSat 2 2 3))] [x63]].
    split; [reflexivity|]. split.
    { split; [apply matchb_spec; vm_compute; reflexivity|]. split; [apply matchb_spec; vm_compute; reflexivity|]. exists (skipn 20 d12_type). split; [|vm_compute; reflexivity].
      assert (P : Param s_boundary d12_bnd (s_boundary ++ [x3d; x22; x61; x20; x62; x22])).
      { split; [apply matchb_spec; vm_compute; reflexivity|]. exists [x22; x61; x20; x62; x22]. split; [right; exists d12_bnd; split; [|reflexivity]|reflexivity]. repeat (apply Q_char; [apply matchb_spec; vm_compute; reflexivity|]). constructor. }
      exists [s_boundary ++ [x3d; x22; x61; x20; x62; x22]]. split; [constructor; [exact P|constructor]|].
      replace (skipn 20 d12_type) with ([] ++ SEMI :: [SP] ++ (s_boundary ++ [x3d; x22; x61; x20; x62; x22]) ++ []) by (vm_compute; reflexivity).
      apply T_elem; [constructor|repeat constructor|eauto|constructor]. }
    split; [repeat split; vm_compute; reflexivity|]. split.
    { split; [apply boundaryb_iff; vm_compute; reflexivity|]. split; [discriminate|]. exists (crlf ++ [x68; x69]). eexists. split; [reflexivity|]. split; [vm_compute; reflexivity|].
      apply E_part with (p := [SP]); [split; [repeat constructor|discriminate]|eexists; reflexivity|]. apply E_part with (p := []); [split; [constructor|discriminate]|eexists; reflexivity|].
      apply E_close with (p := []) (e := crlf ++ [x7a]); [split; [constructor|discriminate]|right; eexists; reflexivity]. }
    split; [repeat constructor; vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
    repeat constructor; try (vm_compute; reflexivity); (eexists; split; [constructor; [|constructor]; exists [HTAB], [SP]; split; [repeat constructor|split; [repeat constructor|reflexivity]]|vm_compute; reflexivity]). }
  split; [exact H|]. split; [intros l K; exact (holds_one _ _ _ K H)|]. intros bnd K E. unfold d12_type in E. apply app_inv_head in E. subst bnd. vm_compute in K. discriminate K.
Qed.
End D12.
