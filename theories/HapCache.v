(** * HAProxy 3.5.0 cache as an RFC 9111 cache

    [hap_cfg] is HAProxy's instance of [Cache.cache_cfg]: a shared cache
    with a clock, no stale serving, no qualified forms, no
    must-understand, no Range storage; the cache section's max-age (60
    seconds by default) is the heuristic lifetime (src/cache.c:
    [http_calc_maxage], "used as a heuristic lifetime (RFC 9111#4.2.2)").

    The storage decision is transcribed from
    [http_check_request_for_cacheability] and
    [http_check_response_for_cacheability] (src/http_ana.c) and
    [http_action_store_cache] (src/cache.c).  Cache-Control values are
    read element by element ([http_find_header] with [full = 0]); the
    element splitter is [HapHeaders.list_words], the one HAProxy uses for
    every comma-separated header ([http_find_hdr_value_end], quote-aware).
    - Request: an Authorization field, or an element that starts with
      "no-store" (and not with max-age, no-cache, max-stale or
      min-fresh), forbids storing.
    - Response: an element equal to "private", "no-cache", "no-store",
      "s-maxage=0", or starting with "private=", "no-cache=",
      "no-store=", forbids storing; so does "max-age=0" without an
      s-maxage element, and "Pragma: no-cache".  A response needs
      freshness information (an element starting with s-maxage or
      max-age, or Expires) or a validator (ETag, Last-Modified).
    - Store: HTTP/1.1 GET, status 200, no Vary (process-vary off, the
      default), an Age field that parses and is within the lifetime, a
      positive remaining lifetime.
    Set-Cookie and size limits only reject, and are left out.

    Results:
    - [hap_elems_eq]: HAProxy's elements are the RFC 9110 §5.6.1 list
      elements ([HapConn.words_E]).
    - [hap_store_sound]: every response HAProxy stores, RFC 9111 §3
      allows a shared cache to store, provided the directives have no
      whitespace before "=" ([tight]: the cache-directive grammar has
      none; the RFC model trims it, HAProxy does not, [hap_cache_lim_ws]).
    - Freshness: [hap_cache_dev_delay]: HAProxy computes the age from the
      Age field alone, without the response delay or the apparent age
      from Date (§4.2.3), so a response that is older than its max-age
      on arrival is served as fresh; [hap_cache_dev_last_maxage]: "max-age=10, max-age=1000" uses
      the last value, where §4.2.1 says the first should be used or the
      response treated as stale. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional Cache HapReqLine HapHeaders.
From FvHttp Require NgxReq NgxConn HapResp HapConn NgxCache CacheMore.
Import ListNotations.
Import String.StringSyntax.

Local Open Scope string_scope.

Definition s2b (s : String.string) : bytes := NgxReq.s2b s.

(** [h]: the cache section's max-age. *)
Definition hap_cfg (h : nat) : cache_cfg :=
  mkCfg true true false false 2026 h false false false None.

(** ** Elements *)

Definition hap_elems (vals : list bytes) : list bytes :=
  flat_map (fun v => filter (fun w => negb (is_nil w)) (list_words (S (length v)) v)) vals.

Lemma hap_elems_eq vals : Forall (all nocrlf) vals -> hap_elems vals = list_elems vals.
Proof.
  induction vals as [|v vs IH]; intros H; [reflexivity|].
  cbn [hap_elems flat_map]. fold (hap_elems vs). rewrite HapResp.list_elems_cons.
  rewrite (HapConn.words_E (S (length v)) v (Forall_inv H) (Nat.lt_succ_diag_r _)), (IH (Forall_inv_tail H)). reflexivity.
Qed.

Lemma field_values_nocrlf n fs : Forall (fun f => all nocrlf (snd f)) fs -> Forall (all nocrlf) (field_values n fs).
Proof.
  intros H. rewrite Forall_forall in *. intros v Hv. unfold field_values in Hv.
  apply in_map_iff in Hv as (f & <- & Hf). apply filter_In in Hf as [Hf _]. exact (H f Hf).
Qed.

(** [s] in lowercase; [le] the lowered element. *)
Definition pre (le s : bytes) : bool := NgxConn.prefixb s le.

Definition cc_elems (fs : list field) : list bytes := hap_elems (field_values s_cache_control fs).

(** ** The request *)

Definition req_nostore_el (le : bytes) : bool :=
  negb (pre le d_max_age || pre le d_no_cache || pre le d_max_stale || pre le d_min_fresh) && pre le d_no_store.

Definition req_nostore (q : list field) : bool := existsb (fun e => req_nostore_el (lower e)) (cc_elems q).

Definition hap_req_cacheable (q : list field) : bool :=
  is_nil_list (field_values s_authorization q) && negb (req_nostore q).

(** ** The response *)

Inductive rcls := CPub | CNull | CCook | CForb | CSMax | CMax | COther.

Definition s_maxage0 : bytes := s2b "max-age=0".
Definition s_smaxage0 : bytes := s2b "s-maxage=0".
Definition s_nc_cookie : bytes := s2b "no-cache=""set-cookie""".
Definition s_private_eq : bytes := s2b "private=".
Definition s_no_cache_eq : bytes := s2b "no-cache=".
Definition s_no_store_eq : bytes := s2b "no-store=".

Definition classify (le : bytes) : rcls :=
  if bytes_eqb le d_public then CPub
  else if bytes_eqb le s_maxage0 then CNull
  else if bytes_eqb le s_nc_cookie then CCook
  else if bytes_eqb le d_private || pre le s_private_eq || bytes_eqb le d_no_cache || pre le s_no_cache_eq
          || bytes_eqb le d_no_store || pre le s_no_store_eq || bytes_eqb le s_smaxage0 then CForb
  else if pre le d_s_maxage then CSMax
  else if pre le d_max_age then CMax
  else COther.

Definition is_cls (k : rcls) (c : rcls) : bool :=
  match k, c with
  | CPub, CPub | CNull, CNull | CCook, CCook | CForb, CForb | CSMax, CSMax | CMax, CMax | COther, COther => true
  | _, _ => false
  end.

Definition any_cls (k : rcls) (fs : list field) : bool := existsb (fun e => is_cls k (classify (lower e))) (cc_elems fs).

Definition s_pragma : bytes := s2b "pragma".

Definition pragma_nc (fs : list field) : bool :=
  match field_values s_pragma fs with v :: _ => bytes_eqb (lower v) d_no_cache | [] => false end.

Definition hap_resp_cacheable (nostore : bool) (fs : list field) : bool :=
  negb (pragma_nc fs)
  && negb ((any_cls CNull fs && negb (any_cls CSMax fs)) || any_cls CForb fs || nostore)
  && (any_cls CSMax fs || any_cls CMax fs || negb (is_nil_list (field_values s_expires fs))
      || negb (is_nil_list (field_values CacheMore.s_etag fs))
      || negb (is_nil_list (field_values CacheMore.s_last_modified fs))).

Definition hap_cacheable (q fs : list field) : bool :=
  hap_req_cacheable q && hap_resp_cacheable (req_nostore q) fs.

(** ** The lifetime: [http_calc_maxage] *)

(** [directive_value]: the word, '=', and at least one more byte. *)
Definition dvalue (le s : bytes) : option bytes :=
  if pre le (s ++ [x3d]) then match skipn (S (length s)) le with [] => None | r => Some r end else None.

Fixpoint digits_acc (acc : nat) (u : bytes) (seen : bool) : option nat :=
  match u with
  | b :: r => if is_digit_s b then digits_acc (acc * 10 + (bnat b - 48)) r true
              else if seen then Some acc else None
  | [] => if seen then Some acc else None
  end.

(** [strtol] after an optional double quote; no digit is an error. *)
Definition strtol (u : bytes) : option nat :=
  match u with b :: r => if byte_eqb b x22 then digits_acc 0 r false else digits_acc 0 u false | [] => None end.

(** [None]: an error (-1); otherwise the last s-maxage and max-age. *)
Fixpoint ages (els : list bytes) (sm ma : option nat) : option (option nat * option nat) :=
  match els with
  | [] => Some (sm, ma)
  | e :: r =>
      let le := lower e in
      match match dvalue le d_s_maxage with
            | Some u => match strtol u with Some n => Some (Some n) | None => None end
            | None => Some sm end with
      | None => None
      | Some sm' =>
          match match dvalue le d_max_age with
                | Some u => match strtol u with Some n => Some (Some n) | None => None end
                | None => Some ma end with
          | None => None
          | Some ma' => ages r sm' ma'
          end
      end
  end.

(** The effective lifetime, the true one, and whether it is relative to
    the response's generation. *)
Definition hap_calc (pdate : bytes -> option nat) (cmax now : nat) (fs : list field) : option (nat * nat * bool) :=
  match ages (cc_elems fs) None None with
  | None => None
  | Some (Some n, _) | Some (None, Some n) => Some (Nat.min n cmax, n, true)
  | Some (None, None) =>
      match field_values s_expires fs with
      | v :: _ =>
          let ex := match pdate v with Some e => e - now | None => 0 end in
          Some (Nat.min ex cmax, ex, false)
      | [] => Some (cmax, cmax, true)
      end
  end.

(** The store-time Age check and the expiry ([object->expire]). *)
Definition hap_expiry (pdate : bytes -> option nat) (cmax now : nat) (fs : list field) : option nat :=
  match hap_calc pdate cmax now fs with
  | None => None
  | Some (eff, tru, rel) =>
      match hap_elems (field_values s_age fs) with
      | [] => if 0 <? eff then Some (now + eff) else None
      | a :: _ =>
          match digits_acc 0 a false with
          | Some age =>
              if tru <? age then None
              else let eff' := if rel && (tru - age <? eff) then tru - age else eff in
                   if 0 <? eff' then Some (now + eff') else None
          | None => None
          end
      end
  end.

Definition hap_store (pdate : bytes -> option nat) (cmax now : nat) (v11 : bool) (m : bytes) (status : nat)
    (q fs : list field) : bool :=
  v11 && bytes_eqb m s_GET && (status =? 200) && is_nil_list (field_values s_vary fs)
  && hap_cacheable q fs && is_some (hap_expiry pdate cmax now fs).

(** ** Soundness of storage *)

(** The cache-directive grammar has no whitespace before '='. *)
Definition tight (vals : list bytes) : Prop :=
  Forall (fun el => forall n w, split_first x3d el = Some (n, w) -> trim n = n) (list_elems vals).

Lemma dir_shape el d : (forall n w, split_first x3d el = Some (n, w) -> trim n = n) -> d_name (parse_dir el) = d ->
  lower el = d \/ exists w, lower el = d ++ x3d :: w.
Proof.
  intros Ht. unfold parse_dir. destruct (split_first x3d el) as [[n w]|] eqn:Es; cbn [d_name]; intros Hd.
  - right. exists (lower w). rewrite (split_first_spec _ _ _ _ Es). rewrite (Ht n w eq_refl) in Hd.
    unfold lower. rewrite map_app. fold (lower n). rewrite Hd. reflexivity.
  - left. exact Hd.
Qed.

Lemma has_elem d fs : has d (cc fs) = true -> exists el, In el (list_elems (field_values s_cache_control fs)) /\ d_name (parse_dir el) = d.
Proof.
  unfold has, first_arg. destruct (find _ _) as [dir|] eqn:Ef; [|discriminate]. intros _.
  apply find_some in Ef as [Hin Heq]. apply bytes_eqb_eq in Heq. unfold cc in Hin.
  apply in_map_iff in Hin as (el & <- & Hel). exists el. auto.
Qed.

Lemma tight_el vals el : tight vals -> In el (list_elems vals) ->
  forall n w, split_first x3d el = Some (n, w) -> trim n = n.
Proof. intros H Hin. unfold tight in H. rewrite Forall_forall in H. exact (H el Hin). Qed.

Lemma elem_any k fs el : Forall (fun f => all nocrlf (snd f)) fs ->
  In el (list_elems (field_values s_cache_control fs)) -> is_cls k (classify (lower el)) = true -> any_cls k fs = true.
Proof.
  intros Hv Hin Hk. unfold any_cls, cc_elems. rewrite hap_elems_eq by exact (field_values_nocrlf _ _ Hv).
  apply existsb_exists. exists el. auto.
Qed.

Lemma forb_of d fs : (d = d_no_store \/ d = d_private) -> Forall (fun f => all nocrlf (snd f)) fs ->
  tight (field_values s_cache_control fs) -> has d (cc fs) = true -> any_cls CForb fs = true.
Proof.
  intros Hd Hv Ht H. destruct (has_elem d fs H) as (el & Hin & Hn).
  apply (elem_any CForb fs el Hv Hin).
  destruct (dir_shape el d (tight_el _ _ Ht Hin) Hn) as [E|(w & E)]; rewrite E;
    destruct Hd as [-> | ->]; reflexivity.
Qed.

Lemma req_nostore_of q : Forall (fun f => all nocrlf (snd f)) q -> tight (field_values s_cache_control q) ->
  v_no_store (cc_view (cc q)) = true -> req_nostore q = true.
Proof.
  intros Hv Ht H. destruct (has_elem d_no_store q H) as (el & Hin & Hn).
  unfold req_nostore, cc_elems. rewrite hap_elems_eq by exact (field_values_nocrlf _ _ Hv).
  apply existsb_exists. exists el. split; [exact Hin|].
  destruct (dir_shape el d_no_store (tight_el _ _ Ht Hin) Hn) as [E|(w & E)]; rewrite E; reflexivity.
Qed.

(** What HAProxy stores, a shared cache may store (RFC 9111 §3), for any
    heuristic lifetime [h]. *)
Theorem hap_store_sound h pdate cmax now v11 m status q fs :
  hap_store pdate cmax now v11 m status q fs = true ->
  Forall (fun f => all nocrlf (snd f)) q -> Forall (fun f => all nocrlf (snd f)) fs ->
  tight (field_values s_cache_control q) -> tight (field_values s_cache_control fs) ->
  may_store (hap_cfg h) m status q fs = true.
Proof.
  intros H Hq Hf Htq Htf. unfold hap_store in H.
  repeat rewrite andb_true_iff in H. destruct H as [[[[[_ Hm] Hs] _] Hc] _].
  apply bytes_eqb_eq in Hm. apply Nat.eqb_eq in Hs. subst m status.
  unfold hap_cacheable, hap_req_cacheable, hap_resp_cacheable in Hc.
  repeat rewrite andb_true_iff in Hc. destruct Hc as [[Ha Hns] [[_ Hr] _]].
  apply negb_true_iff in Hns, Hr. apply orb_false_iff in Hr as [Hr Hnq]. apply orb_false_iff in Hr as [_ Hfb].
  assert (Hq' : v_no_store (cc_view (cc q)) = false).
  { destruct (v_no_store (cc_view (cc q))) eqn:E; [|reflexivity]. rewrite (req_nostore_of q Hq Htq E) in Hns. discriminate. }
  assert (Hns' : v_no_store (cc_view (cc fs)) = false).
  { destruct (v_no_store (cc_view (cc fs))) eqn:E; [|reflexivity].
    rewrite (forb_of d_no_store fs (or_introl eq_refl) Hf Htf E) in Hfb. discriminate. }
  assert (Hpr : v_private (cc_view (cc fs)) = false).
  { destruct (v_private (cc_view (cc fs))) eqn:E; [|reflexivity].
    rewrite (forb_of d_private fs (or_intror eq_refl) Hf Htf E) in Hfb. discriminate. }
  unfold may_store, resp_no_store, private_blocks, mu_active, qualified. cbn [hap_cfg k_mu k_shared k_qualified].
  rewrite Hns', Hpr, Hq', Ha. cbn -[cc_view cc].
  rewrite !orb_true_r. reflexivity.
Qed.

(** ** Deviations *)

Definition hf (n v : String.string) : field := (s2b n, s2b v).
Definition pd : bytes -> option nat := cache_date (hap_cfg 60).
Definition t0 : nat := 200.
Definition st_of (fs : list field) : stored := mkSt (s2b "http://a/") s_GET [] 200 fs t0 t0.

(** Requested at 100, received at 200, max-age=60: the response delay
    alone is past its lifetime. *)
Definition ma60 : list field := [hf "Cache-Control" "max-age=60"].
Definition delayed : stored := mkSt (s2b "http://a/") s_GET [] 200 ma60 100 t0.

Theorem hap_cache_dev_delay :
  hap_store pd 60 t0 true s_GET 200 [] ma60 = true /\ hap_expiry pd 60 t0 ma60 = Some (t0 + 60) /\
  may_store (hap_cfg 60) s_GET 200 [] ma60 = true /\ fresh (hap_cfg 60) t0 delayed = false.
Proof. repeat split; lazy; reflexivity. Qed.

Definition two_ma : list field := [hf "Cache-Control" "max-age=10, max-age=1000"].

Theorem hap_cache_dev_last_maxage :
  hap_store pd 3600 t0 true s_GET 200 [] two_ma = true /\ hap_expiry pd 3600 t0 two_ma = Some (t0 + 1000) /\
  fresh (hap_cfg 3600) (t0 + 100) (st_of two_ma) = false.
Proof. repeat split; lazy; reflexivity. Qed.

(** "no-store =1" is outside the cache-directive grammar; the RFC model
    trims the name and reads no-store, HAProxy does not. *)
Definition ws_ns : list field := [hf "Cache-Control" "no-store =1"; hf "ETag" """a"""].

Theorem hap_cache_lim_ws :
  hap_store pd 60 t0 true s_GET 200 [] ws_ns = true /\ may_store (hap_cfg 60) s_GET 200 [] ws_ns = false.
Proof. split; lazy; reflexivity. Qed.
