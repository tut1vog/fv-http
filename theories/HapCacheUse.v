(** * HAProxy 3.5.0 cache: using a stored response

    [HapCache] says what HAProxy stores.  This file says when HAProxy
    answers from it, transcribed from [http_action_req_cache_use],
    [sha1_hosturi], the Vary code ([http_check_vary_header],
    [accept_encoding_normalizer], [parse_encoding_value],
    [default_normalizer], [accept_encoding_bitmap_cmp],
    [set_secondary_key_encoding], [http_request_build_secondary_key]) in
    src/cache.c, and [http_check_request_for_cacheability] in
    src/http_ana.c.

    - The request ([http_action_req_cache_use],
      [http_check_request_for_cacheability]): only HTTP/1.1 GET and HEAD;
      an Authorization field, a Cache-Control element that starts with
      max-age, no-cache, max-stale or min-fresh, or "Pragma: no-cache"
      without Cache-Control make HAProxy forward the request without
      looking at the cache.
    - The key: [CacheKey.hap_key]; then the entry must not be expired
      ([expire > now]).
    - Vary, [process-vary on]: a response is stored only if every element
      of its Vary is accept-encoding, referer or origin.  The request's
      secondary key has, for Referer and Origin, the value of the single
      line (absent: zeros; two lines: no secondary key, so the cache is
      not used); for Accept-Encoding, a bitmap of the encodings the
      request accepts (at most 15 elements).  The stored entry keeps the
      Referer and Origin of the storing request and, for Accept-Encoding,
      the bitmap of the response's Content-Encoding.  A stored response
      is used when Referer and Origin are equal and the request accepts
      every encoding of the response.  With [process-vary off] (the
      default) a response with Vary is not stored.  Hashes (SHA-1 of the
      key, XXH3 of Referer and Origin) are modelled by their inputs.

    Results:
    - [hap_use_sound]: when HAProxy serves a stored response, RFC 9111 §4
      ([Cache.reuse]) serves it too, provided the request's
      Cache-Control is in the directive grammar ([HapCache.tight]), the
      stored response has no no-cache and is fresh by §4.2 (the expiry
      deviations are [HapCache.hap_cache_dev_delay] and
      [HapCache.hap_cache_dev_last_maxage]), both requests are origin-form
      on connections with the same scheme ([CacheKey.hap_key_dev_scheme]),
      and, when the response varies on Accept-Encoding, the two requests
      carry the same Accept-Encoding.
    - [hap_vary_dev_ae]: that last proviso is needed: a response stored
      for "Accept-Encoding: br, gzip" and encoded with gzip is served to
      "Accept-Encoding: gzip".  §4.1 matches selecting fields only up to
      whitespace, combining and semantically equivalent forms; the client
      does accept the encoding it gets, so this changes which requests
      share a response, not what a client can decode.
    - [hap_vary_store_sound]: with [process-vary on], what HAProxy stores
      is what [HapCache.hap_store_sound] allows: Vary plays no part in
      [Cache.may_store].
    - [hap_use_dev_only_if_cached]: only-if-cached on a miss is forwarded,
      not answered 504 (§5.2.1.7, SHOULD). *)

From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional Cache CacheKey.
From FvHttp Require HapCache NgxConn HapReqLine.
Import ListNotations.
Import String.StringSyntax.

Local Open Scope string_scope.

(** ** The request *)

Definition s_pragma : bytes := s2b "pragma".

Definition pragma_nc (q : list field) : bool :=
  match field_values s_pragma q with v :: _ => bytes_eqb (lower v) d_no_cache | [] => false end.

Definition ign_el (le : bytes) : bool :=
  HapCache.pre le d_max_age || HapCache.pre le d_no_cache || HapCache.pre le d_max_stale || HapCache.pre le d_min_fresh.

Definition hap_req_ignore (q : list field) : bool :=
  negb (is_nil_list (field_values s_authorization q))
  || existsb (fun e => ign_el (lower e)) (HapCache.cc_elems q)
  || (is_nil_list (field_values s_cache_control q) && pragma_nc q).

(** ** Vary *)

Definition s_accept_encoding : bytes := s2b "accept-encoding".
Definition s_referer : bytes := s2b "referer".
Definition s_origin : bytes := s2b "origin".
Definition s_content_encoding : bytes := s2b "content-encoding".

Definition vary_supported (le : bytes) : bool :=
  bytes_eqb le s_accept_encoding || bytes_eqb le s_referer || bytes_eqb le s_origin.

(** [http_check_vary_header]: the lowered names, or [None] (not stored). *)
Definition hap_vary_sig (fs : list field) : option (list bytes) :=
  let els := map lower (HapCache.hap_elems (field_values s_vary fs)) in
  if forallb vary_supported els then Some els else None.

(** [default_normalizer]: [Some None] absent, [Some (Some v)] one line,
    [None] more than one (no secondary key). *)
Definition single (n : bytes) (q : list field) : option (option bytes) :=
  match field_values n q with [] => Some None | [v] => Some (Some v) | _ => None end.

(** [parse_encoding_value] on a lowered element: [None] is -1 (unknown);
    [Some (bit, null)] where [null] says "q=0". *)
Definition enc_table : list (bytes * N) :=
  [(s2b "aes128gcm", 16%N); (s2b "br", 4%N); (s2b "compress", 8%N); (s2b "deflate", 2%N);
   (s2b "exi", 32%N); (s2b "gzip", 1%N); (s2b "identity", 256%N); (s2b "pack200-gzip", 64%N);
   (s2b "x-gzip", 1%N); (s2b "x-compress", 8%N); (s2b "zstd", 128%N)].

Definition enc_star : N := 512.
Definition enc_other : N := 1024.
Definition enc_identity : N := 256.
Definition enc_all : N := 4294967295.

Fixpoint ltrim_spht (u : bytes) : bytes :=
  match u with b :: r => if byte_eqb b SP || byte_eqb b HTAB then ltrim_spht r else u | [] => [] end.

Fixpoint skip_zeros (u : bytes) : bytes :=
  match u with b :: r => if byte_eqb b x30 then skip_zeros r else u | [] => [] end.

Definition s_q0 : bytes := s2b "q=0".

(** What follows the name: optional OWS, then nothing or ";" OWS
    "q=0" ["." zeros]. *)
Definition weight (bit : N) (rest : bytes) : option (N * bool) :=
  match ltrim_spht rest with
  | [] => Some (bit, false)
  | b :: r =>
      if negb (byte_eqb b x3b) then None
      else let w := ltrim_spht r in
           if NgxConn.prefixb s_q0 w then
             let t := skipn 3 w in
             let t := match t with d :: t' => if byte_eqb d x2e then skip_zeros t' else t | [] => t end in
             Some (bit, is_nil t)
           else Some (bit, false)
  end.

Definition parse_enc (le : bytes) : option (N * bool) :=
  match le with
  | [] => None
  | b :: r =>
      if byte_eqb b x2a then weight enc_star r
      else
        let cands := filter (fun p => match fst p with c :: _ => byte_eqb c b | [] => false end) enc_table in
        match cands with
        | [] => None
        | _ =>
            match find (fun p => NgxConn.prefixb (tl (fst p)) r) cands with
            | Some (nm, bit) => weight bit (skipn (length nm - 1) r)
            | None => Some (0%N, false)
            end
        end
  end.

(** The elements [http_find_header] returns with [full = 0]: an empty
    line counts once. *)
Definition ae_elems (q : list field) : list bytes :=
  flat_map (fun v => if is_nil v then [[]] else HapCache.hap_elems [v]) (field_values s_accept_encoding q).

(** [accept_encoding_normalizer]: [None] for 16 elements or more. *)
Definition ae_bitmap (q : list field) : option N :=
  let els := ae_elems q in
  if 16 <=? length els then None
  else if is_nil_list els then Some enc_all
  else
    let '(bm, rej) :=
      fold_left (fun acc e =>
                   let '(bm, rej) := acc in
                   if is_nil e then acc
                   else match parse_enc (lower e) with
                        | Some (v, true) => (bm, N.lor rej v)
                        | Some (v, false) => (N.lor bm v, rej)
                        | None => (N.lor bm enc_other, rej)
                        end) els (enc_identity, 0%N) in
    let bm := if N.testbit bm 9 then enc_all else bm in
    Some (N.ldiff bm rej).

(** [set_secondary_key_encoding]: [None] for an unknown coding (not stored). *)
Definition resp_enc (fs : list field) : option N :=
  let v := fold_left (fun acc e => match acc, parse_enc (lower e) with
                                   | Some a, Some (b, _) => Some (N.lor a b)
                                   | _, _ => None
                                   end)
                     (HapCache.hap_elems (field_values s_content_encoding fs)) (Some 0%N) in
  match v with Some 0%N => Some enc_identity | _ => v end.

(** [accept_encoding_bitmap_cmp] returns 0. *)
Definition ae_ok (stored new : N) : bool :=
  negb (N.testbit stored 10) && N.eqb (N.land stored new) stored.

(** ** Stored entries *)

Record hentry := mkHE {
  he_key : bytes; he_sig : list bytes; he_ae : N; he_ref : option (option bytes);
  he_org : option (option bytes); he_expire : nat }.

(** The entry written for request fields [q0] and response fields [fs]. *)
Definition hap_entry (key : bytes) (q0 fs : list field) (expire : nat) : hentry :=
  mkHE key (match hap_vary_sig fs with Some ns => ns | None => [] end)
       (match resp_enc fs with Some b => b | None => 0%N end)
       (single s_referer q0) (single s_origin q0) expire.

Definition opt_eqb (a b : option bytes) : bool :=
  match a, b with Some x, Some y => bytes_eqb x y | None, None => true | _, _ => false end.

Lemma opt_eqb_eq a b : opt_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; [intros H; apply bytes_eqb_eq in H; subst|]; reflexivity. Qed.

Definition stored_eqb (s : option (option bytes)) (x : option bytes) : bool :=
  match s with Some y => opt_eqb y x | None => false end.

(** The secondary-key check, only for an entry stored with a Vary
    signature; the full key is built first, so any normalizer error is a
    miss. *)
Definition sec_ok (q : list field) (e : hentry) : bool :=
  if is_nil_list (he_sig e) then true
  else match ae_bitmap q, single s_referer q, single s_origin q with
       | Some ae, Some rf, Some og =>
           forallb (fun n =>
                      if bytes_eqb n s_accept_encoding then ae_ok (he_ae e) ae
                      else if bytes_eqb n s_referer then stored_eqb (he_ref e) rf
                      else stored_eqb (he_org e) og)
                   (he_sig e)
       | _, _, _ => false
       end.

Inductive huse := HServe | HFetch | HBypass.

(** [v11]: the request is HTTP/1.1. *)
Definition hap_use (v11 : bool) (now : nat) (key m : bytes) (q : list field) (e : hentry) : huse :=
  if negb v11 || negb (get_or_head m) || hap_req_ignore q then HBypass
  else if negb (bytes_eqb key (he_key e)) then HFetch
  else if negb (now <? he_expire e) then HFetch
  else if negb (sec_ok q e) then HFetch
  else HServe.

Lemma hap_use_serve v11 now key m q e :
  hap_use v11 now key m q e = HServe ->
  get_or_head m = true /\ hap_req_ignore q = false /\ key = he_key e /\ sec_ok q e = true.
Proof.
  unfold hap_use. destruct v11, (get_or_head m), (hap_req_ignore q); cbn [negb orb]; try discriminate.
  destruct (bytes_eqb key (he_key e)) eqn:Ek; [|discriminate]. destruct (now <? he_expire e); [|discriminate].
  destruct (sec_ok q e) eqn:Es; [|discriminate]. intros _. apply bytes_eqb_eq in Ek. auto.
Qed.

(** ** Request directives HAProxy reads *)

Lemma first_arg_none d ds : has d ds = false -> first_arg d ds = None.
Proof. unfold has. destruct (first_arg d ds); [discriminate|reflexivity]. Qed.

Lemma pre_app d w : HapCache.pre (d ++ w) d = true.
Proof.
  unfold HapCache.pre, NgxConn.prefixb. rewrite firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r.
  apply bytes_eqb_eq. reflexivity.
Qed.

Lemma ignore_has d q :
  (d = d_no_cache \/ d = d_max_age \/ d = d_min_fresh) ->
  Forall (fun f => HapReqLine.all HapReqLine.nocrlf (snd f)) q -> HapCache.tight (field_values s_cache_control q) ->
  hap_req_ignore q = false -> has d (cc q) = false.
Proof.
  intros Hd Hv Ht Hi. destruct (has d (cc q)) eqn:E; [|reflexivity]. exfalso.
  destruct (HapCache.has_elem d q E) as (el & Hin & Hn).
  assert (Hpre : ign_el (lower el) = true).
  { destruct (HapCache.dir_shape el d (HapCache.tight_el _ _ Ht Hin) Hn) as [L | (w & L)]; rewrite L;
      destruct Hd as [E1 | [E1 | E1]]; subst d; vm_compute; reflexivity. }
  unfold hap_req_ignore in Hi. apply orb_false_iff in Hi as [Hi _]. apply orb_false_iff in Hi as [_ Hi].
  assert (existsb (fun e => ign_el (lower e)) (HapCache.cc_elems q) = true) as C.
  { apply existsb_exists. exists el. split; [|exact Hpre]. unfold HapCache.cc_elems.
    rewrite HapCache.hap_elems_eq by exact (HapCache.field_values_nocrlf _ _ Hv). exact Hin. }
  congruence.
Qed.

(** ** Soundness of serving *)

Definition hstored (r0 : hreq) (q0 : list field) (status : nat) (fs : list field) (tq tr : nat) : stored :=
  mkSt (hap_target r0) s_GET q0 status fs tq tr.

Lemma single_eq n q q0 x : single n q = Some x -> single n q0 = Some x -> field_values n q = field_values n q0.
Proof.
  unfold single. destruct (field_values n q) as [|v [|v' l]], (field_values n q0) as [|w [|w' l']];
    intros H1 H2; rewrite <- H1 in H2; try discriminate; congruence.
Qed.

Lemma stored_eqb_eq n q0 x : stored_eqb (single n q0) x = true -> single n q0 = Some x.
Proof. unfold stored_eqb. destruct (single n q0); [intros H; apply opt_eqb_eq in H; subst; reflexivity|discriminate]. Qed.

Lemma lb_eqb_refl' l : lb_eqb l l = true.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH, andb_true_r. apply bytes_eqb_eq. reflexivity. Qed.

(** When HAProxy serves a stored response, so does [Cache.reuse]. *)
Theorem hap_use_sound h now r0 r m q0 q status fs tq tr ex ns :
  hap_use true now (hap_key r) m q (hap_entry (hap_key r0) q0 fs ex) = HServe ->
  hap_vary_sig fs = Some ns ->
  hap_ok r0 -> hap_ok r -> h_scheme r = h_scheme r0 ->
  Forall (fun f => HapReqLine.all HapReqLine.nocrlf (snd f)) q ->
  Forall (fun f => HapReqLine.all HapReqLine.nocrlf (snd f)) fs ->
  HapCache.tight (field_values s_cache_control q) ->
  v_no_cache (cc_view (cc fs)) = false ->
  fresh (HapCache.hap_cfg h) now (hstored r0 q0 status fs tq tr) = true ->
  (In s_accept_encoding ns -> field_values s_accept_encoding q = field_values s_accept_encoding q0) ->
  reuse (HapCache.hap_cfg h) now (hap_target r) m q (hstored r0 q0 status fs tq tr) = CServe.
Proof.
  intros Hu Hsig H0 H1 Hs Hvq Hvf Ht Hnc Hf Hae.
  apply hap_use_serve in Hu as (Hgh & Hig & Hk & Hsec). cbn [he_key hap_entry] in Hk.
  assert (Hns : vary_names fs = ns).
  { unfold hap_vary_sig in Hsig. destruct (forallb _ _); [|discriminate]. injection Hsig as <-.
    unfold vary_names. rewrite HapCache.hap_elems_eq by exact (HapCache.field_values_nocrlf _ _ Hvf). reflexivity. }
  assert (Hsup : forallb vary_supported ns = true).
  { unfold hap_vary_sig in Hsig. destruct (forallb _ _) eqn:E; [|discriminate]. injection Hsig as <-. exact E. }
  unfold reuse, unsafe. rewrite Hgh. cbn [negb orb].
  assert (Hkey : key_ok (hap_target r) m (hstored r0 q0 status fs tq tr) = true).
  { unfold key_ok, hstored, s_uri, method_ok, s_req_method.
    rewrite (hap_key_target r r0 H1 H0 Hk Hs), Hgh.
    replace (bytes_eqb (hap_target r0) (hap_target r0)) with true by (symmetry; apply bytes_eqb_eq; reflexivity).
    cbn [andb]. unfold get_or_head in Hgh. apply orb_true_iff in Hgh as [E|E]; rewrite E; [reflexivity|].
    rewrite orb_true_r. reflexivity. }
  assert (Hvm : vary_match q (hstored r0 q0 status fs tq tr) = true).
  { unfold vary_match, hstored, s_resp, s_req. rewrite Hns. apply andb_true_iff. split.
    - apply negb_true_iff. apply not_true_iff_false. intros E. apply existsb_exists in E as (x & Hx & Ex).
      apply bytes_eqb_eq in Ex. subst x. rewrite forallb_forall in Hsup. specialize (Hsup _ Hx). vm_compute in Hsup. discriminate.
    - apply forallb_forall. intros n Hn.
      enough (field_values n q = field_values n q0) as E by (rewrite E; apply lb_eqb_refl').
      unfold sec_ok in Hsec. cbn [he_sig he_ref he_org hap_entry] in Hsec. rewrite Hsig in Hsec.
      destruct ns as [|n0 ns']; [destruct Hn|]. cbn [is_nil_list] in Hsec.
      destruct (ae_bitmap q) as [ae|], (single s_referer q) as [rf|] eqn:Er, (single s_origin q) as [og|] eqn:Eo;
        try discriminate.
      rewrite forallb_forall in Hsec. specialize (Hsec n Hn).
      destruct (bytes_eqb n s_accept_encoding) eqn:Ea.
      + apply bytes_eqb_eq in Ea. subst n. exact (Hae Hn).
      + destruct (bytes_eqb n s_referer) eqn:Ef.
        * apply bytes_eqb_eq in Ef. subst n. exact (single_eq _ _ _ _ Er (stored_eqb_eq _ _ _ Hsec)).
        * rewrite forallb_forall in Hsup. specialize (Hsup n Hn). unfold vary_supported in Hsup.
          rewrite Ea, Ef in Hsup. cbn [orb] in Hsup. apply bytes_eqb_eq in Hsup. subst n.
          exact (single_eq _ _ _ _ Eo (stored_eqb_eq _ _ _ Hsec)). }
  rewrite Hkey, Hvm. cbn [andb negb].
  assert (Hc1 : has d_no_cache (cc q) = false) by (apply ignore_has; auto).
  assert (Hc2 : has d_max_age (cc q) = false) by (apply ignore_has; auto).
  assert (Hc3 : has d_min_fresh (cc q) = false) by (apply ignore_has; auto).
  unfold needs_validation. cbn [cc_view v_no_cache v_max_age v_min_fresh].
  unfold num. rewrite (first_arg_none _ _ Hc2), (first_arg_none _ _ Hc3), Hc1.
  replace (has d_no_cache (cc (s_resp (hstored r0 q0 status fs tq tr)))) with false
    by (symmetry; exact Hnc).
  unfold fresh in Hf. apply Nat.ltb_lt in Hf.
  replace (lifetime (HapCache.hap_cfg h) (hstored r0 q0 status fs tq tr) <=?
           current_age (HapCache.hap_cfg h) now (hstored r0 q0 status fs tq tr)) with false
    by (symmetry; apply Nat.leb_gt; exact Hf).
  reflexivity.
Qed.

(** ** Accept-Encoding *)

Definition hf (n v : String.string) : field := (s2b n, s2b v).
Definition t0 : nat := 1000.
Definition hkey : bytes := s2b "https://a.example/x".
Definition fs_gz : list field := [hf "Cache-Control" "max-age=60"; hf "Vary" "Accept-Encoding"; hf "Content-Encoding" "gzip"].
Definition q_brgz : list field := [hf "Accept-Encoding" "br, gzip"].
Definition q_gz : list field := [hf "Accept-Encoding" "gzip"].
Definition st_gz : stored := mkSt hkey s_GET q_brgz 200 fs_gz t0 t0.

Theorem hap_vary_dev_ae :
  hap_vary_sig fs_gz = Some [s_accept_encoding] /\
  hap_use true t0 hkey s_GET q_gz (hap_entry hkey q_brgz fs_gz (t0 + 60)) = HServe /\
  vary_match q_gz st_gz = false.
Proof. refine (conj _ (conj _ _)); vm_compute; reflexivity. Qed.

(** A client that refuses gzip ("gzip;q=0") is not served the gzip
    response. *)
Theorem hap_vary_ae_refused :
  hap_use true t0 hkey s_GET [hf "Accept-Encoding" "br, gzip;q=0"] (hap_entry hkey q_brgz fs_gz (t0 + 60)) = HFetch.
Proof. vm_compute. reflexivity. Qed.


(** ** Storing with process-vary on *)

(** [http_action_store_cache] with [process-vary on]: [HapCache.hap_store]
    with its "no Vary" replaced by [hap_vary_sig], and a known
    Content-Encoding when the response varies on Accept-Encoding. *)
Definition pv_vary_ok (fs : list field) : bool :=
  match hap_vary_sig fs with
  | Some ns => negb (existsb (bytes_eqb s_accept_encoding) ns) || is_some (resp_enc fs)
  | None => false
  end.

Definition hap_store_pv (pdate : bytes -> option nat) (cmax now : nat) (v11 : bool) (m : bytes) (status : nat)
    (q fs : list field) : bool :=
  v11 && bytes_eqb m s_GET && (status =? 200)
  && pv_vary_ok fs
  && HapCache.hap_cacheable q fs && is_some (HapCache.hap_expiry pdate cmax now fs).

Definition drop_vary (fs : list field) : list field := filter (fun f => negb (bytes_eqb (lower (fst f)) s_vary)) fs.

Lemma fv_drop_vary n fs : bytes_eqb n s_vary = false -> field_values n (drop_vary fs) = field_values n fs.
Proof.
  intros Hn. induction fs as [|[a b] fs IH]; [reflexivity|]. unfold drop_vary in *. cbn [filter fst].
  destruct (bytes_eqb (lower a) s_vary) eqn:Ev; cbn [negb].
  - unfold field_values in *. cbn [filter fst]. rewrite IH.
    apply bytes_eqb_eq in Ev. rewrite Ev. destruct (bytes_eqb s_vary n) eqn:E; [|reflexivity].
    apply bytes_eqb_eq in E. subst n. rewrite (proj2 (bytes_eqb_eq s_vary s_vary) eq_refl) in Hn. discriminate.
  - unfold field_values in *. cbn [filter fst]. destruct (bytes_eqb (lower a) n); cbn [map]; rewrite IH; reflexivity.
Qed.

Lemma fv_drop_vary_vary fs : field_values s_vary (drop_vary fs) = [].
Proof.
  induction fs as [|[a b] fs IH]; [reflexivity|]. unfold drop_vary in *. cbn [filter fst].
  destruct (bytes_eqb (lower a) s_vary) eqn:Ev; cbn [negb]; [exact IH|].
  unfold field_values in *. cbn [filter fst]. rewrite Ev. exact IH.
Qed.

Ltac drop_vary_rw := repeat (rewrite fv_drop_vary by (vm_compute; reflexivity)).

Lemma pv_store pdate cmax now v11 m status q fs :
  hap_store_pv pdate cmax now v11 m status q fs = true ->
  HapCache.hap_store pdate cmax now v11 m status q (drop_vary fs) = true.
Proof.
  unfold hap_store_pv, HapCache.hap_store. rewrite fv_drop_vary_vary. cbn [is_nil_list].
  unfold HapCache.hap_cacheable, HapCache.hap_resp_cacheable, HapCache.any_cls, HapCache.pragma_nc,
    HapCache.hap_expiry, HapCache.hap_calc, HapCache.cc_elems.
  drop_vary_rw. intros H. repeat rewrite andb_true_iff in *. tauto.
Qed.

Lemma may_store_drop c m status q fs : may_store c m status q (drop_vary fs) = may_store c m status q fs.
Proof. unfold may_store, cc, cr_understood. drop_vary_rw. reflexivity. Qed.

(** What HAProxy stores with [process-vary on], RFC 9111 §3 allows, with
    the provisos of [HapCache.hap_store_sound]. *)
Theorem hap_store_pv_sound h pdate cmax now v11 m status q fs :
  hap_store_pv pdate cmax now v11 m status q fs = true ->
  Forall (fun f => HapReqLine.all HapReqLine.nocrlf (snd f)) q ->
  Forall (fun f => HapReqLine.all HapReqLine.nocrlf (snd f)) fs ->
  HapCache.tight (field_values s_cache_control q) -> HapCache.tight (field_values s_cache_control fs) ->
  may_store (HapCache.hap_cfg h) m status q fs = true.
Proof.
  intros H Hq Hf Htq Htf. rewrite <- may_store_drop.
  apply (HapCache.hap_store_sound h pdate cmax now v11 m status q (drop_vary fs) (pv_store _ _ _ _ _ _ _ _ H) Hq).
  - unfold drop_vary. rewrite Forall_forall in *. intros f Hin. apply filter_In in Hin. exact (Hf f (proj1 Hin)).
  - exact Htq.
  - rewrite fv_drop_vary by (vm_compute; reflexivity). exact Htf.
Qed.

(** ** Request directives *)

Definition st_plain : stored := mkSt hkey s_GET [] 200 [hf "Cache-Control" "max-age=60"] t0 t0.

Theorem hap_use_dev_only_if_cached :
  hap_use true t0 (s2b "https://a.example/y") s_GET [hf "Cache-Control" "only-if-cached"]
          (hap_entry hkey [] [hf "Cache-Control" "max-age=60"] (t0 + 60)) = HFetch /\
  reuse (HapCache.hap_cfg 60) t0 (s2b "https://a.example/y") s_GET [hf "Cache-Control" "only-if-cached"] st_plain = CGateway.
Proof. split; lazy; reflexivity. Qed.
