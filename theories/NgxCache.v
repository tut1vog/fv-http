(** * nginx 1.31.10 proxy_cache as an RFC 9111 cache

    [ngx_cfg] is nginx's instance of [Cache.cache_cfg]: a shared cache with
    a clock, no stale serving by default (proxy_cache_use_stale off), no
    qualified no-cache/private forms, case-sensitive dates
    ([ngx_parse_http_time]), no must-understand, no Range storage.

    The storage decision is transcribed from src/http/ngx_http_upstream.c:
    - [ngx_http_upstream_process_cache_control], once per Cache-Control
      field line: if the value contains "no-cache", "no-store" or
      "private" anywhere, case-insensitively ([ngx_strlcasestrn]), the
      response is not cached; otherwise the first "s-maxage=", else the
      first "max-age=", gives [valid_sec = now + n] ([n = 0]: not cached;
      a non-digit: not cacheable).  A later line overrides an earlier one.
      If X-Accel-Expires already set [valid_sec], the line is skipped.
    - [ngx_http_upstream_process_expires]: the first Expires line, only if
      no [valid_sec] yet; a past or unparsable date marks it expired.
    - [ngx_http_upstream_process_accel_expires]: X-Accel-Expires, "@t" or
      a number of seconds; it clears [no_cache] and [expired].
    - Set-Cookie makes the response not cacheable; "Vary: *" too.
    - [ngx_http_upstream_send_response]: without [valid_sec] the
      configured [proxy_cache_valid] time for the status is used ([valid]
      below, 0 for statuses not configured); nothing is stored with
      neither.  Methods: proxy_cache_methods, GET and HEAD by default.
    The stale-while-revalidate and stale-if-error extensions, whose parse
    errors only make a response uncacheable, are left out: the model
    stores a superset of what nginx stores, so the soundness theorem below
    holds for nginx too.

    Results:
    - [ngx_store_sound]: what nginx stores, RFC 9111 §3 allows a shared
      cache to store, provided the status is heuristically cacheable
      (§4.2.2), the request has no Authorization and no no-store, and the
      response has no X-Accel-Expires.
    - Each proviso is needed:
      [ngx_cache_dev_auth] (§3.5: a response to a request with
      Authorization is stored without public, s-maxage or must-revalidate);
      [ngx_cache_dev_req_no_store] (§5.2.1.5, MUST NOT store);
      [ngx_cache_dev_302] (the documented "proxy_cache_valid 200 302 10m"
      stores a 302 with no explicit expiration: 302 is not heuristically
      cacheable, §3); [ngx_cache_dev_ext_maxage] (an extension directive
      "x-max-age=60" is read as max-age, against §5.2 "MUST ignore
      unrecognized cache directives", and a 302 is stored);
      [ngx_cache_dev_xaccel] (X-Accel-Expires overrides "no-store").
    - Freshness: [ngx_cache_dev_age]: nginx ignores the Age field, so a
      response that arrives already stale (max-age=60, Age: 120) is served
      as fresh for 60 seconds (§4.2.3, §4.2.4 MUST NOT serve stale);
      [ngx_cache_dev_last_line]: with two Cache-Control lines max-age=10
      and max-age=1000, nginx uses the last one, where §4.2.1 says the
      first should be used or the response treated as stale. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional Cache.
From FvHttp Require NgxReq NgxConn HapResp.
Import ListNotations.
Import String.StringSyntax.

Local Open Scope string_scope.

Definition s2b (s : String.string) : bytes := NgxReq.s2b s.

(** ** The configuration *)

(** [h]: the heuristic lifetime, here the [proxy_cache_valid] time. *)
Definition ngx_cfg (h : nat) : cache_cfg :=
  mkCfg true true false false 2026 h false false false None.

(** ** The response headers *)

Definition s_x_accel_expires : bytes := s2b "x-accel-expires".
Definition s_set_cookie : bytes := s2b "set-cookie".
Definition s_smaxage_eq : bytes := s2b "s-maxage=".
Definition s_maxage_eq : bytes := s2b "max-age=".

(** What follows the first case-insensitive occurrence of [s]. *)
Definition after_ci (v s : bytes) : option bytes :=
  match find (NgxConn.prefixb s) (NgxConn.suffixes (lower v)) with
  | Some u => Some (skipn (length s) u)
  | None => None
  end.

(** [ngx_http_upstream_process_delta_seconds]: digits up to ',', ';' or
    ' '; another byte is an error; nothing is 0. *)
Fixpoint ngx_delta (acc : nat) (u : bytes) : option nat :=
  match u with
  | [] => Some acc
  | b :: r =>
      if byte_eqb b COMMA || byte_eqb b x3b || byte_eqb b SP then Some acc
      else if is_digit_s b then ngx_delta (acc * 10 + (bnat b - 48)) r else None
  end.

(** [ngx_atoi]: one or more digits. *)
Fixpoint atoi_acc (acc : nat) (u : bytes) : option nat :=
  match u with
  | [] => Some acc
  | b :: r => if is_digit_s b then atoi_acc (acc * 10 + (bnat b - 48)) r else None
  end.
Definition ngx_atoi (u : bytes) : option nat := match u with [] => None | _ => atoi_acc 0 u end.

Record nst := mkN {
  n_valid : option nat;   (* r->cache->valid_sec, absolute *)
  n_no_cache : bool;      (* u->headers_in.no_cache *)
  n_uncache : bool;       (* u->cacheable = 0 *)
  n_expired : bool;       (* u->headers_in.expired *)
  n_exp_seen : bool;      (* u->headers_in.expires *)
  n_xa_seen : bool        (* u->headers_in.x_accel_expires *)
}.

Definition n0 : nst := mkN None false false false false false.

Definition set_valid (st : nst) (e : nat) : nst :=
  mkN (Some e) (n_no_cache st) (n_uncache st) false (n_exp_seen st) (n_xa_seen st).
Definition set_no_cache (st : nst) : nst :=
  mkN (n_valid st) true (n_uncache st) (n_expired st) (n_exp_seen st) (n_xa_seen st).
Definition set_uncache (st : nst) : nst :=
  mkN (n_valid st) (n_no_cache st) true (n_expired st) (n_exp_seen st) (n_xa_seen st).

Definition cc_step (now : nat) (st : nst) (v : bytes) : nst :=
  if is_some (n_valid st) && n_xa_seen st then st
  else if NgxConn.contains_ci v d_no_cache || NgxConn.contains_ci v d_no_store || NgxConn.contains_ci v d_private
  then set_no_cache st
  else match match after_ci v s_smaxage_eq with Some r => Some r | None => after_ci v s_maxage_eq end with
       | None => st
       | Some r =>
           match ngx_delta 0 r with
           | None => set_uncache st
           | Some 0 => set_no_cache st
           | Some n => set_valid st (now + n)
           end
       end.

Definition exp_step (pdate : bytes -> option nat) (now : nat) (st : nst) (v : bytes) : nst :=
  if n_exp_seen st then st
  else
    let st := mkN (n_valid st) (n_no_cache st) (n_uncache st) (n_expired st) true (n_xa_seen st) in
    match n_valid st with
    | Some _ => st
    | None =>
        match pdate v with
        | Some e => if e <? now then mkN (n_valid st) (n_no_cache st) (n_uncache st) true true (n_xa_seen st)
                    else set_valid st e
        | None => mkN (n_valid st) (n_no_cache st) (n_uncache st) true true (n_xa_seen st)
        end
    end.

Definition xa_set (st : nst) (e : nat) : nst :=
  mkN (Some e) false (n_uncache st) false (n_exp_seen st) true.

Definition xa_step (now : nat) (st : nst) (v : bytes) : nst :=
  if n_xa_seen st then st
  else
    let st1 := mkN (n_valid st) (n_no_cache st) (n_uncache st) (n_expired st) (n_exp_seen st) true in
    match v with
    | b :: r =>
        if byte_eqb b x40 then match ngx_atoi r with Some e => xa_set st1 e | None => st1 end
        else match ngx_atoi v with
             | Some 0 => set_uncache st1
             | Some n => xa_set st1 (now + n)
             | None => st1
             end
    | [] => st1
    end.

Definition vary_step (st : nst) (v : bytes) : nst :=
  if n_uncache st then st else if bytes_eqb v [x2a] then set_uncache st else st.

Definition ngx_step (pdate : bytes -> option nat) (now : nat) (st : nst) (f : field) : nst :=
  let n := lower (fst f) in
  if bytes_eqb n s_cache_control then cc_step now st (snd f)
  else if bytes_eqb n s_expires then exp_step pdate now st (snd f)
  else if bytes_eqb n s_x_accel_expires then xa_step now st (snd f)
  else if bytes_eqb n s_set_cookie then set_uncache st
  else if bytes_eqb n s_vary then vary_step st (snd f)
  else st.

Definition ngx_fold (pdate : bytes -> option nat) (now : nat) (fs : list field) : nst :=
  fold_left (ngx_step pdate now) fs n0.

(** [valid]: the [proxy_cache_valid] seconds for a status, 0 if none. *)
Definition ngx_store (valid : nat -> nat) (pdate : bytes -> option nat) (now : nat)
    (m : bytes) (status : nat) (fs : list field) : bool :=
  let st := ngx_fold pdate now fs in
  get_or_head m && negb (n_no_cache st || n_expired st || n_uncache st)
  && (is_some (n_valid st) || negb (valid status =? 0)).

(** When a stored response stops being fresh: [ngx_http_file_cache_read]
    serves it while [now <= valid_sec]. *)
Definition ngx_expiry (valid : nat -> nat) (pdate : bytes -> option nat) (now status : nat) (fs : list field) : nat :=
  match n_valid (ngx_fold pdate now fs) with Some e => e | None => now + valid status end.

(** ** Soundness of storage *)

Lemma infix_trans a b c : NgxConn.infix a b -> NgxConn.infix b c -> NgxConn.infix a c.
Proof.
  intros (a1 & c1 & ->) (a2 & c2 & ->). exists (a2 ++ a1), (c1 ++ c2). rewrite <- !app_assoc. reflexivity.
Qed.

Lemma elems_infix vals el : In el (list_elems vals) -> exists v, In v vals /\ NgxConn.infix el v.
Proof.
  induction vals as [|v vs IH]; [intros []|].
  rewrite HapResp.list_elems_cons. intros H. apply in_app_or in H as [H|H].
  - exists v. split; [left; reflexivity|]. apply NgxConn.elem_infix.
    unfold list_elems, HapResp.E in *. cbn [flat_map]. rewrite app_nil_r. exact H.
  - destruct (IH H) as (v' & Hv & Hi). exists v'. split; [right; exact Hv|exact Hi].
Qed.

(** A directive the RFC reads is written, in some case, in some
    Cache-Control field line. *)
Lemma has_contains d fs : has d (cc fs) = true ->
  exists v, In v (field_values s_cache_control fs) /\ NgxConn.contains_ci v d = true.
Proof.
  unfold has, first_arg. destruct (find _ _) as [dir|] eqn:Ef; [|discriminate]. intros _.
  apply find_some in Ef as [Hin Heq]. apply bytes_eqb_eq in Heq. unfold cc in Hin.
  apply in_map_iff in Hin as (el & <- & Hel). destruct (elems_infix _ _ Hel) as (v & Hv & Hi).
  exists v. split; [exact Hv|].
  assert (Ht : exists t, NgxConn.infix t v /\ lower t = d).
  { unfold parse_dir in Heq. destruct (split_first x3d el) as [[n w]|] eqn:Es; cbn [d_name] in Heq.
    - exists (trim n). split; [|exact Heq]. apply (infix_trans _ n); [apply NgxConn.trim_infix|].
      apply (infix_trans _ el); [|exact Hi]. rewrite (split_first_spec _ _ _ _ Es). exists [], (x3d :: w). reflexivity.
    - exists el. split; [exact Hi|exact Heq]. }
  destruct Ht as (t & (a & c & Hv') & Hl). exact (NgxConn.contains_infix v a t c d Hv' Hl).
Qed.

Definition blocks (v : bytes) : bool := NgxConn.contains_ci v d_no_store || NgxConn.contains_ci v d_private.

Lemma step_xa pdate now st f : n_xa_seen st = false -> bytes_eqb (lower (fst f)) s_x_accel_expires = false ->
  n_xa_seen (ngx_step pdate now st f) = false.
Proof.
  destruct f as [n v]. unfold ngx_step. cbn [fst snd]. intros Hx Hn. rewrite Hn.
  destruct (bytes_eqb (lower n) s_cache_control).
  { unfold cc_step. rewrite Hx, andb_false_r.
    repeat match goal with |- context [if ?c then _ else _] => destruct c | |- context [match ?c with _ => _ end] => destruct c end;
      exact Hx. }
  destruct (bytes_eqb (lower n) s_expires).
  { unfold exp_step. repeat match goal with |- context [if ?c then _ else _] => destruct c | |- context [match ?c with _ => _ end] => destruct c end;
      exact Hx. }
  destruct (bytes_eqb (lower n) s_set_cookie); [exact Hx|].
  destruct (bytes_eqb (lower n) s_vary); [|exact Hx].
  unfold vary_step. repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact Hx.
Qed.

Lemma step_keep pdate now st f : n_no_cache st = true -> n_xa_seen st = false ->
  bytes_eqb (lower (fst f)) s_x_accel_expires = false -> n_no_cache (ngx_step pdate now st f) = true.
Proof.
  destruct f as [n v]. unfold ngx_step. cbn [fst snd]. intros Hc Hx Hn. rewrite Hn.
  destruct (bytes_eqb (lower n) s_cache_control).
  { unfold cc_step. rewrite Hx, andb_false_r.
    repeat match goal with |- context [if ?c then _ else _] => destruct c | |- context [match ?c with _ => _ end] => destruct c end;
      first [reflexivity | exact Hc]. }
  destruct (bytes_eqb (lower n) s_expires).
  { unfold exp_step. repeat match goal with |- context [if ?c then _ else _] => destruct c | |- context [match ?c with _ => _ end] => destruct c end;
      exact Hc. }
  destruct (bytes_eqb (lower n) s_set_cookie); [exact Hc|].
  destruct (bytes_eqb (lower n) s_vary); [|exact Hc].
  unfold vary_step. repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact Hc.
Qed.

Lemma step_set pdate now st n v : n_xa_seen st = false -> bytes_eqb (lower n) s_cache_control = true ->
  blocks v = true -> n_no_cache (ngx_step pdate now st (n, v)) = true.
Proof.
  intros Hx Hn Hb. unfold ngx_step. cbn [fst snd]. rewrite Hn. unfold cc_step. rewrite Hx, andb_false_r.
  unfold blocks in Hb. replace (NgxConn.contains_ci v d_no_cache || NgxConn.contains_ci v d_no_store || NgxConn.contains_ci v d_private) with true;
    [reflexivity|]. rewrite <- orb_assoc, Hb, orb_true_r. reflexivity.
Qed.

Lemma fold_nc pdate now fs : forall st, n_xa_seen st = false -> field_values s_x_accel_expires fs = [] ->
  n_no_cache st = true \/ existsb blocks (field_values s_cache_control fs) = true ->
  n_no_cache (fold_left (ngx_step pdate now) fs st) = true.
Proof.
  induction fs as [|[n v] fs IH]; intros st Hx Hxa H; cbn [fold_left].
  - destruct H as [H|H]; [exact H|discriminate].
  - rewrite HapResp.field_values_cons in Hxa. destruct (bytes_eqb (lower n) s_x_accel_expires) eqn:En; [discriminate|].
    rewrite HapResp.field_values_cons in H.
    apply IH; [exact (step_xa _ _ _ (n, v) Hx En)|exact Hxa|].
    destruct H as [H|H]; [left; exact (step_keep _ _ _ (n, v) H Hx En)|].
    destruct (bytes_eqb (lower n) s_cache_control) eqn:Ec; [|right; exact H].
    cbn [existsb] in H. destruct (blocks v) eqn:Eb.
    + left. exact (step_set _ _ _ _ _ Hx Ec Eb).
    + right. exact H.
Qed.

Lemma blocks_of d fs : (d = d_no_store \/ d = d_private) -> has d (cc fs) = true ->
  existsb blocks (field_values s_cache_control fs) = true.
Proof.
  intros Hd H. destruct (has_contains d fs H) as (v & Hv & Hc). apply existsb_exists. exists v. split; [exact Hv|].
  unfold blocks. destruct Hd as [->| ->]; rewrite Hc; [reflexivity|apply orb_true_r].
Qed.

(** What nginx stores, a shared cache may store (RFC 9111 §3), when the
    status is heuristically cacheable, the request has neither
    Authorization (§3.5) nor no-store (§5.2.1.5), and the response has no
    X-Accel-Expires.  [h] is any heuristic lifetime. *)
Theorem ngx_store_sound h valid pdate now m status q fs :
  ngx_store valid pdate now m status fs = true ->
  200 <= status -> status <> 304 -> status <> 206 -> In status heur_status ->
  field_values s_authorization q = [] -> v_no_store (cc_view (cc q)) = false ->
  field_values s_x_accel_expires fs = [] ->
  may_store (ngx_cfg h) m status q fs = true.
Proof.
  intros H H200 H304 H206 Hh Ha Hq Hxa. unfold ngx_store in H.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [Hm Hn].
  apply negb_true_iff in Hn. apply orb_false_iff in Hn as [Hn _]. apply orb_false_iff in Hn as [Hn _]. unfold ngx_fold in Hn.
  assert (Hns : v_no_store (cc_view (cc fs)) = false).
  { destruct (v_no_store (cc_view (cc fs))) eqn:E; [|reflexivity].
    rewrite (fold_nc _ _ fs n0 eq_refl Hxa (or_intror (blocks_of d_no_store fs (or_introl eq_refl) E))) in Hn.
    discriminate. }
  assert (Hpr : v_private (cc_view (cc fs)) = false).
  { destruct (v_private (cc_view (cc fs))) eqn:E; [|reflexivity].
    rewrite (fold_nc _ _ fs n0 eq_refl Hxa (or_intror (blocks_of d_private fs (or_intror eq_refl) E))) in Hn.
    discriminate. }
  assert (Hst : existsb (Nat.eqb status) heur_status = true) by
    (apply existsb_exists; exists status; split; [exact Hh|apply Nat.eqb_refl]).
  assert (H1 : is_1xx_c status = false) by (unfold is_1xx_c; apply andb_false_iff; right; apply Nat.ltb_ge; lia).
  assert (H3 : (status =? 304) = false) by (apply Nat.eqb_neq; exact H304).
  assert (H6 : (status =? 206) = false) by (apply Nat.eqb_neq; exact H206).
  unfold may_store, resp_no_store, private_blocks, mu_active, qualified. cbn [ngx_cfg k_mu k_shared k_qualified].
  rewrite Hm, H1, H3, H6, Hns, Hpr, Hq, Ha, Hst. cbn [is_nil_list].
  rewrite !orb_true_r, !andb_true_r. reflexivity.
Qed.

(** ** Deviations *)

Definition hf (n v : String.string) : field := (s2b n, s2b v).
Definition pd : bytes -> option nat := cache_date (ngx_cfg 0).
Definition t0 : nat := 2000.
Definition none_valid : nat -> nat := fun _ => 0.
Definition cc60 : list field := [hf "Cache-Control" "max-age=60"].

Theorem ngx_cache_dev_auth :
  ngx_store none_valid pd t0 s_GET 200 cc60 = true /\
  may_store (ngx_cfg 0) s_GET 200 [hf "Authorization" "Basic eDp5"] cc60 = false.
Proof. split; lazy; reflexivity. Qed.

Theorem ngx_cache_dev_req_no_store :
  ngx_store none_valid pd t0 s_GET 200 cc60 = true /\
  may_store (ngx_cfg 0) s_GET 200 [hf "Cache-Control" "no-store"] cc60 = false.
Proof. split; lazy; reflexivity. Qed.

(** "proxy_cache_valid 200 302 10m;" (the nginx documentation's example). *)
Definition doc_valid : nat -> nat := fun s => if (s =? 200) || (s =? 302) then 600 else 0.
Definition loc : list field := [hf "Location" "/x"].

Theorem ngx_cache_dev_302 :
  ngx_store doc_valid pd t0 s_GET 302 loc = true /\ may_store (ngx_cfg 600) s_GET 302 [] loc = false.
Proof. split; lazy; reflexivity. Qed.

Definition ext_ma : list field := [hf "Cache-Control" "x-max-age=60"].

Theorem ngx_cache_dev_ext_maxage :
  ngx_store none_valid pd t0 s_GET 302 ext_ma = true /\ ngx_expiry none_valid pd t0 302 ext_ma = t0 + 60 /\
  may_store (ngx_cfg 0) s_GET 302 [] ext_ma = false.
Proof. split; [|split]; lazy; reflexivity. Qed.

Definition xa_ns : list field := [hf "Cache-Control" "no-store"; hf "X-Accel-Expires" "60"].

Theorem ngx_cache_dev_xaccel :
  ngx_store none_valid pd t0 s_GET 200 xa_ns = true /\ may_store (ngx_cfg 0) s_GET 200 [] xa_ns = false.
Proof. split; lazy; reflexivity. Qed.

(** A response received at [t0], already 120 seconds old. *)
Definition aged : list field := [hf "Cache-Control" "max-age=60"; hf "Age" "120"].
Definition st_of (fs : list field) : stored := mkSt (s2b "http://a/") s_GET [] 200 fs t0 t0.

Theorem ngx_cache_dev_age :
  ngx_store none_valid pd t0 s_GET 200 aged = true /\ ngx_expiry none_valid pd t0 200 aged = t0 + 60 /\
  may_store (ngx_cfg 0) s_GET 200 [] aged = true /\ fresh (ngx_cfg 0) t0 (st_of aged) = false.
Proof. repeat split; lazy; reflexivity. Qed.

Definition two_ma : list field := [hf "Cache-Control" "max-age=10"; hf "Cache-Control" "max-age=1000"].

Theorem ngx_cache_dev_last_line :
  ngx_store none_valid pd t0 s_GET 200 two_ma = true /\ ngx_expiry none_valid pd t0 200 two_ma = t0 + 1000 /\
  fresh (ngx_cfg 0) (t0 + 100) (st_of two_ma) = false.
Proof. repeat split; lazy; reflexivity. Qed.
