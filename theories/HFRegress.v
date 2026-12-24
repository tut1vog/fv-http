(** * HF-I-A, the four corrected definitions (HF-D1 to HF-D4)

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
    [AuditFixes.range_only_on_200] (D4). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Cache CacheMore Origin AuditFixes
  HFContext HFConditional HFProcessing.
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
