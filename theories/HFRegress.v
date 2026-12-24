(** * HF-I-A, the corrected definitions (HF-D1 to HF-D8)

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
    ([HFVia], D8). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Cache CacheMore Origin AuditFixes
  HFContext HFConditional HFProcessing Proxy ClientReq HFVia HFProxy.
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
  - destruct G as (_ & bnd & ct & C & _ & B & _). change (field_values s_content_type (rfields old_partial)) with [s_multipart] in C.
    apply (f_equal (fun l => length (hd [] l))) in C. cbn [hd] in C. rewrite length_app in C.
    destruct bnd; [discriminate B|]. cbn [length] in C. lia.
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
