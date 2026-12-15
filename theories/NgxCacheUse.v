(** * nginx 1.31.10 proxy_cache: using a stored response

    [NgxCache] says what nginx stores.  This file says when nginx answers
    from what it stored, transcribed from src/http/ngx_http_file_cache.c
    and src/http/ngx_http_upstream.c (release-1.31.10), default
    configuration ([proxy_cache_methods GET HEAD], [proxy_cache_convert_head
    on], [proxy_cache_use_stale off], [proxy_cache_bypass] unset,
    [proxy_cache_revalidate] a parameter).

    - The key ([ngx_http_file_cache_create_key], [ngx_http_file_cache_read]):
      the MD5 of the [proxy_cache_key] string, and the stored key string is
      compared byte for byte, so a hit means equal key strings
      ([CacheKey.ngx_key]).
    - Vary ([ngx_http_upstream_process_vary], [ngx_http_file_cache_vary],
      [ngx_http_file_cache_vary_header]): the Vary lines are joined with
      ", "; a value of exactly "*" or longer than 128 bytes is not cached
      ([NgxCache.vary_step] has the first).  The value is lowercased and
      cut at spaces and commas; for each name the request lines of that
      name are joined with "," (for Accept-Charset, Accept-Encoding and
      Accept-Language each line is first cut at spaces and commas), and
      the MD5 of "name:value\r\n"... is the variant.  A stored response is
      used only if the request's variant equals the stored one.  The MD5
      is modelled by its input: [ngx_variant] is the list of pairs, and
      [variant_bytes_inj] shows the input bytes determine the pairs.
    - Freshness ([ngx_http_file_cache_read]): the stored [valid_sec]
      ([NgxCache.ngx_expiry]) must not be before now.  The request's
      Cache-Control and Pragma are not read.
    - Expired ([ngx_http_upstream_cache], the variables
      [$upstream_cache_last_modified] and [$upstream_cache_etag] in
      [ngx_http_proxy_cache_headers]): with [proxy_cache_revalidate on]
      the request is sent with If-Modified-Since (the stored
      Last-Modified, written again by [ngx_http_time]) and If-None-Match
      (the stored ETag); both are kept only for a 200 or 206, and an ETag
      longer than 128 bytes is not kept ([ngx_http_file_cache_set_header]).

    Results:
    - [ngx_use_sound]: when nginx serves a stored response, RFC 9111 §4
      ([Cache.reuse]) serves it too, provided the request has no
      Cache-Control, the stored response no no-cache, it is fresh by
      §4.2 (the expiry deviations are [NgxCache.ngx_cache_dev_age] and
      [NgxCache.ngx_cache_dev_last_line]), the Host is the stored one
      ([CacheKey.ngx_key_dev_target_uri]), and the Vary provisos hold.
    - Each Vary proviso is needed: [ngx_vary_dev_tab] (a tab after a comma
      in Vary hides the next name, so a response that varies on Cookie is
      served to every cookie), [ngx_vary_dev_star] ("Vary: Accept-Encoding,
      *" is stored and served; §4.1 "*" always fails to match),
      [ngx_vary_dev_empty] (an empty field and an absent one match).
    - [ngx_use_dev_no_cache]: a request with "Cache-Control: no-cache" is
      served from the cache (§5.2.1.4 states this as the client's
      preference; [Cache.reuse] validates); [ngx_use_dev_only_if_cached]:
      a request with only-if-cached that misses is forwarded, not answered
      504 (§5.2.1.7, SHOULD).
    - [ngx_reval_sound]: the validation request carries the stored ETag in
      If-None-Match, as [CacheMore.validation_fields] does, and an
      If-Modified-Since that denotes the stored Last-Modified;
      [ngx_reval_dev_long_etag]: a 200 with an ETag longer than 128 bytes
      and a Last-Modified is validated with If-Modified-Since alone,
      against §4.3.1 "MUST send the relevant entity tags". *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional Cache CacheKey.
From FvHttp Require NgxCache CacheMore Origin.
Import ListNotations.
Import String.StringSyntax.

Local Open Scope string_scope.

(** ** Separated lists *)

Fixpoint sepjoin (sep : bytes) (l : list bytes) : bytes :=
  match l with [] => [] | [v] => v | v :: r => v ++ sep ++ sepjoin sep r end.

Definition free_of (c : byte) (u : bytes) : bool := forallb (fun b => negb (byte_eqb b c)) u.

Lemma sep_split c a b x y :
  free_of c a = true -> free_of c b = true -> a ++ c :: x = b ++ c :: y -> a = b /\ x = y.
Proof.
  revert b. induction a as [|d a IH]; intros [|e b] Ha Hb E; cbn [app] in E.
  - injection E as ->. auto.
  - injection E as <- _. cbn in Hb. rewrite (proj2 (byte_eqb_eq c c) eq_refl) in Hb. discriminate.
  - injection E as -> _. cbn in Ha. rewrite (proj2 (byte_eqb_eq c c) eq_refl) in Ha. discriminate.
  - injection E as -> E. cbn in Ha, Hb. apply andb_true_iff in Ha as [_ Ha]. apply andb_true_iff in Hb as [_ Hb].
    destruct (IH b Ha Hb E) as [-> ->]. auto.
Qed.

Lemma sepjoin_nil c l : Forall (fun t => t <> []) l -> sepjoin [c] l = [] -> l = [].
Proof.
  intros H E. destruct l as [|t [|t' l]]; [reflexivity| |]; inversion H; subst; cbn in E.
  - contradiction.
  - destruct t; [contradiction|discriminate].
Qed.

(** Nonempty elements without [c] are recovered from their join. *)
Lemma sepjoin_inj c l1 l2 :
  Forall (fun t => t <> [] /\ free_of c t = true) l1 -> Forall (fun t => t <> [] /\ free_of c t = true) l2 ->
  sepjoin [c] l1 = sepjoin [c] l2 -> l1 = l2.
Proof.
  revert l2. induction l1 as [|t l1 IH]; intros l2 H1 H2 E.
  - symmetry. apply (sepjoin_nil c); [exact (Forall_impl _ (fun _ H => proj1 H) H2)|symmetry; exact E].
  - inversion H1 as [|? ? [Ht Hc] H1']; subst.
    destruct l2 as [|u l2]; [apply sepjoin_nil in E; [discriminate|exact (Forall_impl _ (fun _ H => proj1 H) H1)]|].
    inversion H2 as [|? ? [Hu Hd] H2']; subst.
    destruct l1 as [|t' l1], l2 as [|u' l2]; cbn [sepjoin] in E.
    + rewrite E. reflexivity.
    + exfalso. assert (free_of c t = true) as Hf by exact Hc. rewrite E in Hf. unfold free_of in Hf.
      rewrite forallb_app in Hf. cbn in Hf. rewrite (proj2 (byte_eqb_eq c c) eq_refl), andb_false_r in Hf. discriminate.
    + exfalso. assert (free_of c u = true) as Hf by exact Hd. rewrite <- E in Hf. unfold free_of in Hf.
      rewrite forallb_app in Hf. cbn in Hf. rewrite (proj2 (byte_eqb_eq c c) eq_refl), andb_false_r in Hf. discriminate.
    + cbn [app] in E. destruct (sep_split c t u _ _ Hc Hd E) as [-> E'].
      f_equal. exact (IH (u' :: l2) H1' H2' E').
Qed.

(** ** nginx's word splitting: at spaces and commas *)

Definition ngx_sep (b : byte) : bool := byte_eqb b SP || byte_eqb b COMMA.

Fixpoint toks_acc (cur : bytes) (u : bytes) : list bytes :=
  match u with
  | [] => if is_nil cur then [] else [rev cur]
  | b :: r =>
      if ngx_sep b then (if is_nil cur then toks_acc [] r else rev cur :: toks_acc [] r)
      else toks_acc (b :: cur) r
  end.

Definition ngx_toks (u : bytes) : list bytes := toks_acc [] u.

Lemma toks_acc_ok cur u :
  free_of COMMA cur = true -> Forall (fun t => t <> [] /\ free_of COMMA t = true) (toks_acc cur u).
Proof.
  revert cur. induction u as [|b u IH]; intros cur Hc; cbn [toks_acc].
  - destruct cur as [|x cur]; [constructor|]. constructor; [|constructor]. split.
    + intros E. apply (f_equal (@length byte)) in E. rewrite length_rev in E. discriminate.
    + unfold free_of in *. rewrite forallb_forall in *. intros y Hy. apply Hc. apply in_rev, Hy.
  - destruct (ngx_sep b) eqn:Es.
    + destruct cur as [|x cur]; cbn [is_nil]; [exact (IH [] eq_refl)|]. constructor; [|exact (IH [] eq_refl)]. split.
      * intros E. apply (f_equal (@length byte)) in E. rewrite length_rev in E. discriminate.
      * unfold free_of in *. rewrite forallb_forall in *. intros y Hy. apply Hc. apply in_rev, Hy.
    + apply IH. cbn [free_of forallb]. unfold ngx_sep in Es. apply orb_false_iff in Es as [_ Es].
      rewrite Es. exact Hc.
Qed.

Lemma ngx_toks_ok u : Forall (fun t => t <> [] /\ free_of COMMA t = true) (ngx_toks u).
Proof. apply toks_acc_ok. reflexivity. Qed.

(** ** The variant *)

Definition ngx_normalized (n : bytes) : bool :=
  bytes_eqb n (s2b "accept-charset") || bytes_eqb n (s2b "accept-encoding") || bytes_eqb n (s2b "accept-language").

(** What [ngx_http_file_cache_vary_header] hashes for name [n]. *)
Definition ngx_hval (n : bytes) (q : list field) : bytes :=
  sepjoin [COMMA] (flat_map (fun v => if ngx_normalized n then ngx_toks v else [v]) (field_values n q)).

(** The Vary lines joined by [ngx_http_upstream_process_vary]. *)
Definition ngx_vary_value (fs : list field) : bytes := sepjoin [COMMA; SP] (field_values s_vary fs).

Definition ngx_vary_names (vv : bytes) : list bytes := ngx_toks (lower vv).

Definition ngx_variant (vv : bytes) (q : list field) : list (bytes * bytes) :=
  map (fun n => (n, ngx_hval n q)) (ngx_vary_names vv).

(** The MD5 input of [ngx_http_file_cache_vary] (after the key's own
    MD5): "name:value\r\n" per name. *)
Definition variant_bytes (l : list (bytes * bytes)) : bytes :=
  concat (map (fun p => fst p ++ x3a :: snd p ++ [CR; LF]) l).

Theorem variant_bytes_inj l1 l2 :
  map fst l1 = map fst l2 -> Forall (fun p => free_of CR (snd p) = true) l1 ->
  Forall (fun p => free_of CR (snd p) = true) l2 ->
  variant_bytes l1 = variant_bytes l2 -> l1 = l2.
Proof.
  revert l2. induction l1 as [|[n v] l1 IH]; intros [|[m w] l2] Hn H1 H2 E; try discriminate; [reflexivity|].
  cbn in Hn. injection Hn as <- Hn. inversion H1 as [|? ? Hv H1']; inversion H2 as [|? ? Hw H2']; subst.
  unfold variant_bytes in E. cbn [map concat] in E. rewrite <- !app_assoc in E. apply app_inv_head in E.
  cbn [app] in E. injection E as E. rewrite <- !app_assoc in E. cbn [app] in E.
  destruct (sep_split CR v w _ _ Hv Hw E) as [-> E']. injection E' as E'.
  f_equal. exact (IH l2 Hn H1' H2' E').
Qed.

Fixpoint pl_eqb (a b : list (bytes * bytes)) : bool :=
  match a, b with
  | (n, v) :: a', (m, w) :: b' => bytes_eqb n m && bytes_eqb v w && pl_eqb a' b'
  | [], [] => true
  | _, _ => false
  end.

Lemma pl_eqb_eq a b : pl_eqb a b = true -> a = b.
Proof.
  revert b. induction a as [|[n v] a IH]; intros [|[m w] b]; cbn; try discriminate; [reflexivity|].
  intros H. repeat rewrite andb_true_iff in H. destruct H as [[H1 H2] H3].
  apply bytes_eqb_eq in H1, H2. subst. f_equal. exact (IH b H3).
Qed.

(** ** Stored entries *)

Record nentry := mkNE {
  ne_key : bytes; ne_vary : bytes; ne_variant : list (bytes * bytes);
  ne_valid : nat; ne_etag : bytes; ne_lm : option civil }.

Definition ngx_year : nat := k_year (NgxCache.ngx_cfg 0).

Definition ngx_validators_kept (status : nat) : bool := (status =? 200) || (status =? 206).

Definition ngx_etag (fs : list field) : bytes :=
  match field_values CacheMore.s_etag fs with v :: _ => if length v <=? 128 then v else [] | [] => [] end.

Definition ngx_lm (fs : list field) : option civil :=
  match field_values CacheMore.s_last_modified fs with v :: _ => http_date_civil ngx_year v | [] => None end.

(** The entry nginx writes for request fields [q0] and a response
    [status], [fs] whose expiry is [valid] ([NgxCache.ngx_expiry]). *)
Definition ngx_entry (key : bytes) (q0 : list field) (status : nat) (fs : list field) (valid : nat) : nentry :=
  let vv := ngx_vary_value fs in
  mkNE key vv (ngx_variant vv q0) valid
       (if ngx_validators_kept status then ngx_etag fs else [])
       (if ngx_validators_kept status then ngx_lm fs else None).

(** ** Using an entry *)

(** [ngx_http_proxy_cache_headers]: If-Modified-Since, then If-None-Match. *)
Definition ngx_reval_fields (e : nentry) : list field :=
  match ne_lm e with Some c => [(s_if_modified_since, Origin.imf_render c)] | None => [] end ++
  (if is_nil (ne_etag e) then [] else [(s_if_none_match, ne_etag e)]).

Inductive nuse := NServe | NValidate (vf : list field) | NFetch | NBypass.

Definition ngx_use (reval : bool) (now : nat) (key m : bytes) (q : list field) (e : nentry) : nuse :=
  if negb (get_or_head m) then NBypass
  else if negb (bytes_eqb key (ne_key e)) then NFetch
  else if negb (pl_eqb (ngx_variant (ne_vary e) q) (ne_variant e)) then NFetch
  else if ne_valid e <? now then
    (if reval && negb (is_nil_list (ngx_reval_fields e)) then NValidate (ngx_reval_fields e) else NFetch)
  else NServe.

Lemma ngx_use_serve reval now key m q e :
  ngx_use reval now key m q e = NServe ->
  get_or_head m = true /\ key = ne_key e /\ ngx_variant (ne_vary e) q = ne_variant e /\ now <= ne_valid e.
Proof.
  unfold ngx_use. destruct (get_or_head m); [|discriminate]. destruct (bytes_eqb key (ne_key e)) eqn:Ek; [|discriminate].
  destruct (pl_eqb _ _) eqn:Ev; [|discriminate]. destruct (Nat.ltb_spec (ne_valid e) now).
  - destruct (reval && _); discriminate.
  - intros _. apply bytes_eqb_eq in Ek. apply pl_eqb_eq in Ev. auto.
Qed.

(** ** Soundness of serving *)

(** The request lines of a nominated field that nginx's hash tells apart:
    none, or one nonempty line, which for the three normalized names is
    written as nginx's words joined by ", ". *)
Definition tidy (n : bytes) (q : list field) : Prop :=
  field_values n q = [] \/
  exists v, field_values n q = [v] /\ v <> [] /\ (ngx_normalized n = true -> v = sepjoin [COMMA; SP] (ngx_toks v)).

Lemma toks_nonempty v : v <> [] -> v = sepjoin [COMMA; SP] (ngx_toks v) -> ngx_toks v <> [].
Proof. intros Hv E Ht. rewrite Ht in E. exact (Hv E). Qed.

Lemma sepjoin_nonempty c l : Forall (fun t => t <> []) l -> l <> [] -> sepjoin [c] l <> [].
Proof. intros H Hl E. exact (Hl (sepjoin_nil c l H E)). Qed.

Lemma hval_of n q v :
  field_values n q = [v] -> ngx_hval n q = if ngx_normalized n then sepjoin [COMMA] (ngx_toks v) else v.
Proof.
  intros H. unfold ngx_hval. rewrite H. cbn [flat_map]. rewrite app_nil_r.
  destruct (ngx_normalized n); reflexivity.
Qed.

Lemma hval_none n q : field_values n q = [] -> ngx_hval n q = [].
Proof. intros H. unfold ngx_hval. rewrite H. reflexivity. Qed.

Lemma hval_one_nonempty n q v :
  field_values n q = [v] -> v <> [] -> (ngx_normalized n = true -> v = sepjoin [COMMA; SP] (ngx_toks v)) ->
  ngx_hval n q <> [].
Proof.
  intros H Hv Hc. rewrite (hval_of _ _ _ H). destruct (ngx_normalized n) eqn:En; [|exact Hv].
  apply sepjoin_nonempty.
  - exact (Forall_impl _ (fun _ H => proj1 H) (ngx_toks_ok v)).
  - exact (toks_nonempty v Hv (Hc eq_refl)).
Qed.

Lemma hval_tidy n q q' :
  tidy n q -> tidy n q' -> ngx_hval n q = ngx_hval n q' -> field_values n q = field_values n q'.
Proof.
  intros [H|(v & H & Hv & Hc)] [H'|(w & H' & Hw & Hd)] E.
  - rewrite H, H'. reflexivity.
  - rewrite (hval_none _ _ H) in E. exfalso. exact (hval_one_nonempty n q' w H' Hw Hd (eq_sym E)).
  - rewrite (hval_none _ _ H') in E. exfalso. exact (hval_one_nonempty n q v H Hv Hc E).
  - rewrite H, H'. rewrite (hval_of _ _ _ H), (hval_of _ _ _ H') in E. f_equal.
    destruct (ngx_normalized n) eqn:En; [|exact E].
    rewrite (Hc eq_refl), (Hd eq_refl). f_equal. exact (sepjoin_inj COMMA _ _ (ngx_toks_ok v) (ngx_toks_ok w) E).
Qed.

Lemma lb_eqb_refl l : lb_eqb l l = true.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH, andb_true_r. apply bytes_eqb_eq. reflexivity. Qed.

Lemma variant_vals vv q q' n :
  ngx_variant vv q = ngx_variant vv q' -> In n (ngx_vary_names vv) -> ngx_hval n q = ngx_hval n q'.
Proof.
  unfold ngx_variant. generalize (ngx_vary_names vv). intros ns. induction ns as [|x ns IH]; [intros _ []|].
  cbn [map]. intros E [<-|Hin]; injection E as E1 E2; [exact E1|exact (IH E2 Hin)].
Qed.

Lemma cc_nil q : field_values s_cache_control q = [] -> cc q = [].
Proof. intros H. unfold cc. rewrite H. reflexivity. Qed.

(** When nginx serves a stored response, so does [Cache.reuse]. *)
Theorem ngx_use_sound h ph reval now r0 r status fs tq tr valid :
  ngx_use reval now (ngx_key ph r) (q_method r) (q_fields r)
          (ngx_entry (ngx_key ph r0) (q_fields r0) status fs valid) = NServe ->
  no_slash ph = true -> ngx_ok r0 -> ngx_ok r -> q_method r0 = s_GET -> q_host r = q_host r0 ->
  field_values s_cache_control (q_fields r) = [] ->
  v_no_cache (cc_view (cc fs)) = false ->
  fresh (NgxCache.ngx_cfg h) now (stored_of r0 status fs tq tr) = true ->
  vary_names fs = ngx_vary_names (ngx_vary_value fs) -> ~ In [x2a] (vary_names fs) ->
  Forall (fun n => tidy n (q_fields r) /\ tidy n (q_fields r0)) (vary_names fs) ->
  reuse (NgxCache.ngx_cfg h) now (abs_uri r) (q_method r) (q_fields r) (stored_of r0 status fs tq tr) = CServe.
Proof.
  intros Hu Hp H0 H1 Hm0 Hh Hcc Hnc Hf Hvn Hstar Ht.
  apply ngx_use_serve in Hu as (Hgh & Hk & Hv & _). cbn [ne_key ne_vary ne_variant ngx_entry] in Hk, Hv.
  unfold reuse. unfold unsafe. rewrite Hgh. cbn [negb orb].
  assert (Hkey : key_ok (abs_uri r) (q_method r) (stored_of r0 status fs tq tr) = true).
  { unfold key_ok, stored_of, s_uri, method_ok, s_req_method.
    rewrite (ngx_key_target_uri ph r r0 Hp H1 H0 Hk Hh), Hm0, Hgh.
    replace (bytes_eqb (abs_uri r0) (abs_uri r0)) with true by (symmetry; apply bytes_eqb_eq; reflexivity).
    cbn [andb]. unfold get_or_head in Hgh. apply orb_true_iff in Hgh as [E|E]; rewrite E; [reflexivity|].
    rewrite orb_true_r. reflexivity. }
  assert (Hvm : vary_match (q_fields r) (stored_of r0 status fs tq tr) = true).
  { unfold vary_match, stored_of, s_resp, s_req. apply andb_true_iff. split.
    - apply negb_true_iff. apply not_true_iff_false. intros E. apply existsb_exists in E as (x & Hx & Ex).
      apply bytes_eqb_eq in Ex. subst x. exact (Hstar Hx).
    - apply forallb_forall. intros n Hn. rewrite Forall_forall in Ht. destruct (Ht n Hn) as [Ta Tb].
      rewrite Hvn in Hn. rewrite (hval_tidy n _ _ Ta Tb (variant_vals _ _ _ n Hv Hn)). apply lb_eqb_refl. }
  rewrite Hkey, Hvm. cbn [andb negb].
  assert (Hnv : needs_validation (NgxCache.ngx_cfg h) now (q_fields r) (stored_of r0 status fs tq tr) = false).
  { unfold needs_validation. rewrite (cc_nil _ Hcc). unfold stored_of at 1. cbn [s_resp]. rewrite Hnc.
    unfold fresh in Hf. apply Nat.ltb_lt in Hf.
    replace (lifetime (NgxCache.ngx_cfg h) (stored_of r0 status fs tq tr) <=?
             current_age (NgxCache.ngx_cfg h) now (stored_of r0 status fs tq tr)) with false
      by (symmetry; apply Nat.leb_gt; exact Hf).
    reflexivity. }
  rewrite Hnv. reflexivity.
Qed.

(** ** Vary deviations *)

Definition hf (n v : String.string) : field := (s2b n, s2b v).
Definition t0 : nat := 1000.
Definition key0 : bytes := s2b "httpbackend/x".
Definition cc60 : field := hf "Cache-Control" "max-age=60".
Definition st_v (q0 fs : list field) : stored := mkSt (s2b "http://a/x") s_GET q0 200 fs t0 t0.
Definition use_v (q q0 fs : list field) : nuse := ngx_use true t0 key0 s_GET q (ngx_entry key0 q0 200 fs (t0 + 60)).

(** "Vary: Accept-Encoding,<TAB>Cookie": nginx's name is "\tcookie",
    which no request field has, so the cookie is not part of the variant. *)
Definition vary_tab : list field := [cc60; (s2b "Vary", s2b "Accept-Encoding," ++ [HTAB] ++ s2b "Cookie")].

Theorem ngx_vary_dev_tab :
  NgxCache.ngx_store NgxCache.none_valid NgxCache.pd t0 s_GET 200 vary_tab = true /\
  use_v [hf "Cookie" "s=bob"] [hf "Cookie" "s=alice"] vary_tab = NServe /\
  vary_match [hf "Cookie" "s=bob"] (st_v [hf "Cookie" "s=alice"] vary_tab) = false.
Proof. refine (conj _ (conj _ _)); vm_compute; reflexivity. Qed.

Definition vary_star : list field := [cc60; hf "Vary" "Accept-Encoding, *"].

Theorem ngx_vary_dev_star :
  NgxCache.ngx_store NgxCache.none_valid NgxCache.pd t0 s_GET 200 vary_star = true /\
  use_v [hf "Cookie" "s=bob"] [hf "Cookie" "s=alice"] vary_star = NServe /\
  vary_match [hf "Cookie" "s=bob"] (st_v [hf "Cookie" "s=alice"] vary_star) = false.
Proof. refine (conj _ (conj _ _)); vm_compute; reflexivity. Qed.

Definition vary_dbg : list field := [cc60; hf "Vary" "X-Debug"].

Theorem ngx_vary_dev_empty :
  use_v [hf "X-Debug" ""] [] vary_dbg = NServe /\ vary_match [hf "X-Debug" ""] (st_v [] vary_dbg) = false.
Proof. split; vm_compute; reflexivity. Qed.

(** ** Request directives *)

Definition st_plain : stored := st_v [] [cc60].

Theorem ngx_use_dev_no_cache :
  use_v [hf "Cache-Control" "no-cache"] [] [cc60] = NServe /\
  reuse (NgxCache.ngx_cfg 0) t0 (s2b "http://a/x") s_GET [hf "Cache-Control" "no-cache"] st_plain = CValidate.
Proof. split; lazy; reflexivity. Qed.

Theorem ngx_use_dev_only_if_cached :
  ngx_use true t0 (s2b "httpbackend/y") s_GET [hf "Cache-Control" "only-if-cached"]
          (ngx_entry key0 [] 200 [cc60] (t0 + 60)) = NFetch /\
  reuse (NgxCache.ngx_cfg 0) t0 (s2b "http://a/y") s_GET [hf "Cache-Control" "only-if-cached"] st_plain = CGateway.
Proof. split; lazy; reflexivity. Qed.

(** ** The validation request *)

Lemma finish_ok c r c' : finish c r = Some c' -> civil_ok c' = true.
Proof.
  unfold finish. destruct r; [|discriminate]. destruct (civil_ok c) eqn:E; [|discriminate].
  intros H; injection H as <-. exact E.
Qed.

Ltac parse_ok :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] => destruct x
         end; intros H; try discriminate; eapply finish_ok; exact H.

Lemma imf_ok u c : imf_fixdate u = Some c -> civil_ok c = true.
Proof. unfold imf_fixdate. parse_ok. Qed.

Lemma rfc850_ok y u c : rfc850_date y u = Some c -> civil_ok c = true.
Proof. unfold rfc850_date. parse_ok. Qed.

Lemma asctime_ok u c : asctime_date u = Some c -> civil_ok c = true.
Proof. unfold asctime_date. parse_ok. Qed.

Lemma http_date_civil_ok y u c : http_date_civil y u = Some c -> civil_ok c = true.
Proof.
  unfold http_date_civil. destruct (imf_fixdate u) eqn:E1.
  - intros H; injection H as <-. exact (imf_ok _ _ E1).
  - destruct (rfc850_date y u) eqn:E2.
    + intros H; injection H as <-. exact (rfc850_ok _ _ _ E2).
    + apply asctime_ok.
Qed.

Lemma civil_ok_year c : civil_ok c = true -> c_year c < 10 ^ 4.
Proof.
  unfold civil_ok. intros H. repeat rewrite andb_true_iff in H. destruct H as [[[[[[[H _] _] _] _] _] _] _].
  apply Nat.leb_le in H. eapply Nat.le_lt_trans; [exact H|]. vm_compute. lia.
Qed.

Definition s_lm : bytes := CacheMore.s_last_modified.

(** With [proxy_cache_revalidate on], an expired 200 or 206 whose ETag
    fits in 128 bytes is validated with that ETag in If-None-Match, which
    is what [CacheMore.validation_fields] sends, and with an
    If-Modified-Since that reads back as the stored Last-Modified. *)
Theorem ngx_reval_sound key q0 status fs valid e lmv lms c tq tr :
  ngx_validators_kept status = true ->
  field_values CacheMore.s_etag fs = [e] -> e <> [] -> length e <= 128 ->
  field_values s_lm fs = lmv :: lms -> http_date_civil ngx_year lmv = Some c ->
  field_values s_if_none_match (ngx_reval_fields (ngx_entry key q0 status fs valid)) =
    field_values s_if_none_match (CacheMore.validation_fields false (mkSt [] s_GET q0 status fs tq tr)) /\
  exists v, field_values s_if_modified_since (ngx_reval_fields (ngx_entry key q0 status fs valid)) = [v] /\
            http_date ngx_year v = http_date ngx_year lmv.
Proof.
  intros Hk He Hne Hl Hlm Hc.
  assert (Hent : ngx_reval_fields (ngx_entry key q0 status fs valid) =
                 [(s_if_modified_since, Origin.imf_render c); (s_if_none_match, e)]).
  { unfold ngx_reval_fields, ngx_entry, ngx_etag, ngx_lm. cbn [ne_lm ne_etag]. rewrite Hk.
    unfold s_lm in Hlm. rewrite He, Hlm, Hc. apply Nat.leb_le in Hl. rewrite Hl.
    destruct e as [|b e]; [contradiction|reflexivity]. }
  rewrite Hent. split.
  - rewrite (CacheMore.validation_sends_etag (mkSt [] s_GET q0 status fs tq tr) e [] He). vm_compute. reflexivity.
  - exists (Origin.imf_render c). split; [vm_compute; reflexivity|].
    pose proof (http_date_civil_ok _ _ _ Hc) as Hok.
    rewrite (Origin.http_date_render _ _ Hok (civil_ok_year _ Hok)). unfold http_date. rewrite Hc. reflexivity.
Qed.

(** A 200 with a 130-byte ETag and a Last-Modified: the stored ETag is
    dropped, and the validation request has If-Modified-Since only. *)
Definition long_tag : bytes := [x22] ++ repeat x61 128 ++ [x22].
Definition fs_long : list field :=
  [cc60; (s2b "ETag", long_tag); hf "Last-Modified" "Sun, 06 Nov 1994 08:49:37 GMT"].

Theorem ngx_reval_dev_long_etag :
  NgxCache.ngx_store NgxCache.none_valid NgxCache.pd t0 s_GET 200 fs_long = true /\
  (exists vf, ngx_use true (t0 + 61) key0 s_GET [] (ngx_entry key0 [] 200 fs_long (t0 + 60)) = NValidate vf /\
              field_values s_if_none_match vf = [] /\ field_values s_if_modified_since vf <> []) /\
  field_values s_if_none_match (CacheMore.validation_fields false (st_v [] fs_long)) = [long_tag].
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
  eexists. split; [vm_compute; reflexivity|]. split; vm_compute; [reflexivity|discriminate].
Qed.
