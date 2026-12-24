(** * HF-I-A, the context of request processing (HF02)

    RFC 9110 §13-§15 state what a server may answer in terms of facts
    that are not in the request: which role it plays, which
    representation is selected, what the answer would have been without
    the conditions, what the server supports.  [ctx] lists those facts,
    one field each; docs/hf-i-a-v1.md says of every field whether it is
    protocol state, a policy the RFC leaves open, or environment.

    Nothing here is an algorithm.  [level] tells the two strengths of
    the RFC's rules apart: at [Must] a behaviour is allowed unless a MUST
    or MUST NOT excludes it, at [Should] the SHOULDs are obeyed too.

    No security notion is used: the imports are the RFC layer only
    (scripts/check-hf.sh checks the whole import closure). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Range Cache CacheMore.
Import ListNotations.

Inductive level := Must | Should.

(** ** Roles (§13.2.1, RFC 9111 §4.3.2)

    [RCacheHit]: a cache that may answer the request from a stored
    response; [RCacheMiss]: a cache that holds none it may use;
    [RRelay]: neither the origin server nor able to act as a cache for
    the target. *)
Inductive role := ROrigin | RCacheHit | RCacheMiss | RRelay.

Record resp := mkResp { status : nat; rfields : list field; rbody : bytes }.

(** What a range unit other than bytes means to the server (§14.1, §14.2):
    not understood; understood, but the range-set is invalid for it;
    understood and valid, but not supported for the target. *)
Inductive ounit := UUnknown | UInvalid | UUnsupported.

Record ctx := mkCtx {
  x_role : role;
  x_year : nat;                       (* the recipient's clock, for rfc850-date *)
  x_rep : rep;                        (* the selected representation: exists, ETag, Last-Modified *)
  x_ims_date : option nat;            (* the date If-Modified-Since is compared with *)
  x_lm_strong : bool;                 (* Last-Modified is a strong validator, §8.8.2.2 *)
  x_selects : bytes -> bool;          (* extension methods: selects or modifies a representation *)
  x_pre : nat;                        (* status without the conditions, before the content is processed *)
  x_base : resp -> Prop;              (* the possible responses without the conditions and Range *)
  x_data : bytes;                     (* the selected representation's data *)
  x_applied : bool;                   (* the requested change appears to be applied already *)
  x_range : bool;                     (* Range is supported for the target *)
  x_bytes : bool;                     (* ... with the bytes unit *)
  x_other : bytes -> bytes -> ounit;  (* the other units: unit name, range-set *)
  x_small : list (nat * nat) -> bool; (* "many small ranges", §14.2 *)
  x_gap : nat;                        (* overhead of a part, §15.3.7.2 *)
  x_tags : list etag                  (* a cache's own stored entity tags it may add, RFC 9111 §4.3.2 *)
}.

(** ** Methods *)

(** §13.2.1: CONNECT, OPTIONS and TRACE do not select or modify a
    representation; the other methods of RFC 9110 do; for an extension
    method its definition says, so the context does. *)
Definition no_rep_method (m : bytes) : bool :=
  bytes_eqb m s_CONNECT_c || bytes_eqb m s_OPTIONS_c || bytes_eqb m s_TRACE_c.

Definition s_POST_h : bytes := bytes_of [80;79;83;84].
Definition s_PUT_h : bytes := bytes_of [80;85;84].
Definition s_DELETE_h : bytes := bytes_of [68;69;76;69;84;69].

Definition rep_method (m : bytes) : bool :=
  get_or_head m || bytes_eqb m s_POST_h || bytes_eqb m s_PUT_h || bytes_eqb m s_DELETE_h.

Definition selects (x : ctx) (m : bytes) : bool :=
  negb (no_rep_method m) && (rep_method m || x_selects x m).

(** §9.2.1: the safe methods change no state; [Cache.unsafe] is their
    complement. *)
Definition state_changing (m : bytes) : bool := unsafe m.

(** ** Fields of the request *)

Definition present (n : bytes) (q : request) : Prop := field_values n (req_fields q) <> [].
Definition presentb (n : bytes) (q : request) : bool := negb (is_nil_list (field_values n (req_fields q))).

Lemma presentb_spec n q : presentb n q = true <-> present n q.
Proof. unfold presentb, present. destruct (field_values n (req_fields q)); simpl; split; congruence. Qed.

Lemma presentb_false n q : presentb n q = false <-> ~ present n q.
Proof. rewrite <- presentb_spec. destruct (presentb n q); split; congruence. Qed.

(** The conditional fields defined by RFC 9110 (§13.1). *)
Definition cond_names : list bytes :=
  [s_if_match; s_if_none_match; s_if_modified_since; s_if_unmodified_since; s_if_range].

(** ** Statuses *)

Definition is_2xx (s : nat) : bool := (200 <=? s) && (s <? 300).
Definition is_4xx (s : nat) : bool := (400 <=? s) && (s <? 500).

(** §13.2.1: without the conditions the answer would be 2xx or 412. *)
Definition pre_ok (x : ctx) : bool := is_2xx (x_pre x) || (x_pre x =? 412).

(** Who evaluates (§13.2.1; RFC 9111 §4.3.2: a cache only on a response it
    can reuse). *)
Definition evaluator (x : ctx) : bool :=
  match x_role x with ROrigin | RCacheHit => true | _ => false end.

(** ** Well-formed contexts

    The facts are about one server and one request, so they agree with
    each other.  [wf_base]: a server that answers has an answer.
    [wf_early]: a redirect or failure found before the content is
    processed is the answer.  [wf_data]: the 200 to a GET carries the
    selected representation.  [wf_date]: a modification date, when there
    is one, is what If-Modified-Since is compared with; only a cache
    puts another date in its place (RFC 9111 §4.3.2). *)
Record wf (x : ctx) (q : request) : Prop := mkWf {
  wf_base : evaluator x = true -> exists r, x_base x r;
  wf_early : pre_ok x = false -> forall r, x_base x r -> status r = x_pre x;
  wf_data : forall r, x_base x r -> req_method q = s_GET -> status r = 200 -> rbody r = x_data x;
  wf_date : forall t, r_lm (x_rep x) = Some t -> x_ims_date x = Some t;
  wf_date_origin : x_role x = ROrigin -> x_ims_date x = r_lm (x_rep x)
}.

(** ** Two derived contexts *)

Definition no_other : bytes -> bytes -> ounit := fun _ _ => UUnknown.

(** An origin server that will answer [b] to the bare request. *)
Definition origin_ctx (year pre : nat) (r : rep) (strong applied ranges : bool) (b : resp) (data : bytes) : ctx :=
  mkCtx ROrigin year r (r_lm r) strong (fun _ => true) pre (eq b) data applied ranges ranges
        no_other (fun _ => false) 80 [].

(** A cache and a stored response: the role comes from [Cache.reuse], the
    representation and the dates from the stored fields.  [same_clock] is
    the one fact of §8.8.2.2 the stored response cannot show.  Only a
    stored 200 is used here; a stored 206 is left to HF-IV. *)
Definition cache_role (c : cache_cfg) (now : nat) (u : bytes) (q : request) (st : stored) : role :=
  match reuse c now u (req_method q) (req_fields q) st with
  | CServe => if s_status st =? 200 then RCacheHit else RCacheMiss
  | _ => RCacheMiss
  end.

Definition cache_lm_strong (c : cache_cfg) (same_clock : bool) (st : stored) : bool :=
  match stored_lm c st, cache_date_field c s_date (s_resp st) with
  | Some lm, Some d => same_clock && (lm + 1 <=? d)
  | _, _ => false
  end.

Definition cache_resp (c : cache_cfg) (now : nat) (q : request) (st : stored) (data : bytes) : resp :=
  mkResp (s_status st) (serve_fields c now st) (if bytes_eqb (req_method q) s_HEAD_c then [] else data).

Definition cache_ctx (c : cache_cfg) (now : nat) (u : bytes) (q : request) (st : stored)
  (data : bytes) (same_clock : bool) (tags : list etag) : ctx :=
  mkCtx (cache_role c now u q st) (k_year c)
        (mkRep true (stored_etag st) (stored_lm c st))
        (r_lm (stored_rep c st)) (cache_lm_strong c same_clock st)
        (fun _ => false) (s_status st) (eq (cache_resp c now q st data)) data false
        (k_range c) (k_range c) no_other (fun _ => false) 80 tags.

Theorem origin_ctx_wf year pre r strong applied ranges b data q :
  (is_2xx pre || (pre =? 412) = false -> status b = pre) ->
  (req_method q = s_GET -> status b = 200 -> rbody b = data) ->
  wf (origin_ctx year pre r strong applied ranges b data) q.
Proof.
  intros H1 H2. constructor; cbn.
  - intros _. exists b. reflexivity.
  - intros E r0 <-. exact (H1 E).
  - intros r0 <-. exact H2.
  - auto.
  - reflexivity.
Qed.

Theorem cache_ctx_wf c now u q st data sc tags : wf (cache_ctx c now u q st data sc tags) q.
Proof.
  constructor; cbn.
  - intros _. eexists. reflexivity.
  - intros _ r <-. reflexivity.
  - intros r <- Hm _. unfold cache_resp. cbn. rewrite Hm. reflexivity.
  - intros t H. rewrite H. reflexivity.
  - unfold cache_role. destruct (reuse _ _ _ _ _ _); [destruct (_ =? _)| | |]; discriminate.
Qed.

(** A cache evaluates only on a stored 200 it may serve without asking
    the origin server, and then the method is GET or HEAD. *)
Theorem cache_evaluates_only_hit c now u q st data sc tags :
  evaluator (cache_ctx c now u q st data sc tags) = true ->
  reuse c now u (req_method q) (req_fields q) st = CServe /\ s_status st = 200 /\
  get_or_head (req_method q) = true.
Proof.
  unfold evaluator. cbn. unfold cache_role.
  destruct (reuse c now u (req_method q) (req_fields q) st) eqn:E; try discriminate.
  destruct (s_status st =? 200) eqn:S; [|discriminate]. intros _.
  apply Nat.eqb_eq in S. destruct (reuse_serve _ _ _ _ _ _ E) as (_ & M & _).
  unfold method_ok in M. apply andb_true_iff in M. tauto.
Qed.

(** A date the cache put in for a missing Last-Modified is never strong. *)
Theorem cache_missing_lm_not_strong c now u q st data sc tags :
  stored_lm c st = None -> x_lm_strong (cache_ctx c now u q st data sc tags) = false.
Proof. intros H. cbn. unfold cache_lm_strong. rewrite H. reflexivity. Qed.
