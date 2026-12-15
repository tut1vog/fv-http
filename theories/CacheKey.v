(** * Cache keys and what the origin reads

    A cache that serves request [r2] the response it stored for [r1]
    promises that the origin would have answered [r2] as it answered
    [r1].  The origin answers from what it reads: the request target and
    Host the cache forwarded, and the request fields (the latter is what
    Vary is for, RFC 9111 §4.1, and lives in [NgxCacheUse] and
    [HapCacheUse]).  So the key must be at least as fine as what is
    forwarded: [KeySound key view ok] says that two admissible requests
    with the same key are forwarded with the same [view] (target and
    Host).  [key_sound_origin]: then every origin, whatever it does with
    the view (any normalization included, [key_sound_map]), answers both
    alike.  The opposite direction (one resource under two keys) only
    costs a miss.

    - nginx 1.31.10, [proxy_cache_key] default "$scheme$proxy_host$request_uri",
      [proxy_pass] without a URI (target forwarded as received) and the
      default [proxy_set_header Host $proxy_host]:
      [ngx_default_key_sound].  The key leaves out the client's Host, which
      is sound only because the Host is rewritten too:
      [ngx_key_dev_target_uri] (two target URIs, one key, against RFC 9111
      §4 "the presented target URI and that of the stored response match"),
      [ngx_key_host_poison] (with the common "proxy_set_header Host $host"
      and the default key, the origin reads two Hosts under one key).
      [ngx_uri_key_poison]: a key on the decoded path ($uri) with the raw
      target forwarded.
    - HAProxy 3.5.0, [sha1_hosturi] (src/cache.c): "https://" + the first
      Host + the URI for an origin-form request, the URI alone when it has
      an authority; the URI and Host are forwarded unchanged
      ([Pair.hap_fwd_req]).  [hap_key_sound] for origin-form requests
      whose Host has no '/'; [hap_key_abs_collide] (an absolute-form and an
      origin-form request share a key, the origin reads two targets) and
      [hap_key_dev_scheme] (one key for an http and an https target URI). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional Cache.
From FvHttp Require NgxReq.
Import ListNotations.
Import String.StringSyntax.

Local Open Scope string_scope.

Definition s2b (s : String.string) : bytes := NgxReq.s2b s.

(** ** Requests as a cache sees them *)

(** [q_ruri]: the request target in origin form (path and query) as
    received; [q_host]: the authority the request names (the Host field,
    or the authority of an absolute-form target). *)
Record creq := mkQ {
  q_scheme : bytes; q_host : bytes; q_ruri : bytes; q_method : bytes; q_fields : list field }.

Definition s_colon_slashes : bytes := s2b "://".

(** The target URI (RFC 9110 §7.1), the RFC 9111 primary key. *)
Definition abs_uri (r : creq) : bytes := q_scheme r ++ s_colon_slashes ++ q_host r ++ q_ruri r.

Definition stored_of (r : creq) (status : nat) (fs : list field) (tq tr : nat) : stored :=
  mkSt (abs_uri r) (q_method r) (q_fields r) status fs tq tr.

(** ** Key soundness *)

Definition KeySound {R K F : Type} (key : R -> K) (view : R -> F) (ok : R -> Prop) : Prop :=
  forall r1 r2, ok r1 -> ok r2 -> key r1 = key r2 -> view r1 = view r2.

Theorem key_sound_origin {R K F A : Type} (key : R -> K) (view : R -> F) ok (o : F -> A) :
  KeySound key view ok -> forall r1 r2, ok r1 -> ok r2 -> key r1 = key r2 -> o (view r1) = o (view r2).
Proof. intros H r1 r2 H1 H2 Hk. rewrite (H r1 r2 H1 H2 Hk). reflexivity. Qed.

(** An origin that normalizes what it reads (e.g. [Sender.normalize]),
    or a proxy that forwards a function of the target (nginx's
    [proxy_pass] with a URI part), keeps a sound key sound. *)
Theorem key_sound_map {R K F G : Type} (key : R -> K) (view : R -> F) ok (g : F -> G) :
  KeySound key view ok -> KeySound key (fun r => g (view r)) ok.
Proof. intros H r1 r2 H1 H2 Hk. cbv beta. rewrite (H r1 r2 H1 H2 Hk). reflexivity. Qed.

(** ** Where a path starts *)

Definition no_slash (h : bytes) : bool := forallb (fun b => negb (byte_eqb b x2f)) h.
Definition slash_first (u : bytes) : bool := match u with b :: _ => byte_eqb b x2f | [] => false end.

(** A prefix without '/' followed by a path is split in one way only. *)
Lemma split_slash a1 a2 u1 u2 :
  no_slash a1 = true -> no_slash a2 = true -> slash_first u1 = true -> slash_first u2 = true ->
  a1 ++ u1 = a2 ++ u2 -> a1 = a2 /\ u1 = u2.
Proof.
  revert a2. induction a1 as [|c a1 IH]; intros [|d a2] H1 H2 Hu1 Hu2 E; cbn [app] in E.
  - auto.
  - destruct u1 as [|b u1]; [discriminate|]. injection E as -> _. cbn in Hu1, H2.
    rewrite Hu1 in H2. discriminate.
  - destruct u2 as [|b u2]; [discriminate|]. injection E as -> _. cbn in Hu2, H1.
    rewrite Hu2 in H1. discriminate.
  - injection E as -> E. cbn [no_slash forallb] in H1, H2.
    apply andb_true_iff in H1 as [_ H1]. apply andb_true_iff in H2 as [_ H2].
    destruct (IH a2 H1 H2 Hu1 Hu2 E) as [-> ->]. auto.
Qed.

Lemma no_slash_app a b : no_slash (a ++ b) = no_slash a && no_slash b.
Proof. unfold no_slash. apply forallb_app. Qed.

(** ** nginx *)

(** "$scheme$proxy_host$request_uri" *)
Definition ngx_key (ph : bytes) (r : creq) : bytes := q_scheme r ++ ph ++ q_ruri r.

(** What the origin reads with the default configuration: the method
    ([proxy_cache_convert_head on] sends a HEAD as GET), the Host
    [$proxy_host] and the target as received. *)
Definition ngx_view (ph : bytes) (r : creq) : bytes * bytes := (ph, q_ruri r).

(** Cached requests: GET or HEAD, a scheme without '/', an origin-form
    target. *)
Definition ngx_ok (r : creq) : Prop :=
  get_or_head (q_method r) = true /\ no_slash (q_scheme r) = true /\ slash_first (q_ruri r) = true.

Theorem ngx_default_key_sound ph : no_slash ph = true -> KeySound (ngx_key ph) (ngx_view ph) ngx_ok.
Proof.
  intros Hp r1 r2 (_ & Hs1 & Hu1) (_ & Hs2 & Hu2) Hk. unfold ngx_key in Hk. rewrite !app_assoc in Hk.
  assert (A1 : no_slash (q_scheme r1 ++ ph) = true) by (rewrite no_slash_app, Hs1, Hp; reflexivity).
  assert (A2 : no_slash (q_scheme r2 ++ ph) = true) by (rewrite no_slash_app, Hs2, Hp; reflexivity).
  destruct (split_slash _ _ _ _ A1 A2 Hu1 Hu2 Hk) as [_ E].
  unfold ngx_view. rewrite E. reflexivity.
Qed.

(** With the default key, two requests that share a key and a Host share
    the target URI, so [Cache.key_ok] holds. *)
Theorem ngx_key_target_uri ph r1 r2 :
  no_slash ph = true -> ngx_ok r1 -> ngx_ok r2 -> ngx_key ph r1 = ngx_key ph r2 -> q_host r1 = q_host r2 ->
  abs_uri r1 = abs_uri r2.
Proof.
  intros Hp (_ & Hs1 & Hu1) (_ & Hs2 & Hu2) Hk Hh. unfold ngx_key in Hk. rewrite !app_assoc in Hk.
  assert (A1 : no_slash (q_scheme r1 ++ ph) = true) by (rewrite no_slash_app, Hs1, Hp; reflexivity).
  assert (A2 : no_slash (q_scheme r2 ++ ph) = true) by (rewrite no_slash_app, Hs2, Hp; reflexivity).
  destruct (split_slash _ _ _ _ A1 A2 Hu1 Hu2 Hk) as [E1 E2].
  apply app_inv_tail in E1. unfold abs_uri. rewrite E1, E2, Hh. reflexivity.
Qed.

Definition ph0 : bytes := s2b "backend".
Definition qa : creq := mkQ (s2b "http") (s2b "a.example") (s2b "/x") (s2b "GET") [].
Definition qb : creq := mkQ (s2b "http") (s2b "b.example") (s2b "/x") (s2b "GET") [].

(** Two virtual hosts proxied by one location share cache entries: one
    key, two target URIs, so [Cache.reuse] would not serve one for the
    other ([other_uri_not_served]).  The origin still reads the same
    request, because the Host is rewritten to [$proxy_host]. *)
Theorem ngx_key_dev_target_uri :
  ngx_key ph0 qa = ngx_key ph0 qb /\ abs_uri qa <> abs_uri qb /\ ngx_view ph0 qa = ngx_view ph0 qb.
Proof. split; [reflexivity|split; [vm_compute; discriminate|reflexivity]]. Qed.

(** "proxy_set_header Host $host" with the default key: the origin reads
    two Hosts under one key, the shape of Host-header cache poisoning. *)
Definition ngx_view_host (r : creq) : bytes * bytes := (q_host r, q_ruri r).

Theorem ngx_key_host_poison :
  ngx_ok qa /\ ngx_ok qb /\ ngx_key ph0 qa = ngx_key ph0 qb /\ ngx_view_host qa <> ngx_view_host qb.
Proof. vm_compute. repeat split; discriminate. Qed.

(** A key on the decoded path ("$scheme$host$uri"; nginx's [$uri] has
    percent-escapes decoded, [ngx_http_parse_complex_uri]) while the raw
    target is forwarded: "/a%2Fb" and "/a/b" share a key, and %2F is not
    "/" to an origin (RFC 3986 §2.2: reserved characters are not
    equivalent to their percent-encodings). *)
Definition hexd (b : byte) : option nat :=
  let n := bnat b in
  if (48 <=? n) && (n <=? 57) then Some (n - 48)
  else if (65 <=? n) && (n <=? 70) then Some (n - 55)
  else if (97 <=? n) && (n <=? 102) then Some (n - 87) else None.

Fixpoint pct_decode (u : bytes) : bytes :=
  match u with
  | b :: ((h :: l :: r) as t) =>
      if byte_eqb b x25 then
        match hexd h, hexd l with
        | Some x, Some y => match Byte.of_nat (x * 16 + y) with Some c => c :: pct_decode r | None => b :: pct_decode t end
        | _, _ => b :: pct_decode t
        end
      else b :: pct_decode t
  | _ => u
  end.

Definition ngx_uri_key (r : creq) : bytes := q_scheme r ++ q_host r ++ pct_decode (q_ruri r).

Definition qe : creq := mkQ (s2b "http") (s2b "a.example") (s2b "/a%2Fb") (s2b "GET") [].
Definition qs : creq := mkQ (s2b "http") (s2b "a.example") (s2b "/a/b") (s2b "GET") [].

Theorem ngx_uri_key_poison :
  ngx_ok qe /\ ngx_ok qs /\ ngx_uri_key qe = ngx_uri_key qs /\ ngx_view_host qe <> ngx_view_host qs.
Proof. vm_compute. repeat split; discriminate. Qed.

(** ** HAProxy *)

(** [h_abs]: the URI has an authority ([HTX_SL_F_HAS_AUTHORITY]);
    [h_host]: the first Host field; [h_scheme]: the scheme of the
    connection the request came on. *)
Record hreq := mkHq { h_scheme : bytes; h_host : bytes; h_uri : bytes; h_abs : bool }.

Definition s_https_pfx : bytes := s2b "https://".

Definition hap_key (r : hreq) : bytes := if h_abs r then h_uri r else s_https_pfx ++ h_host r ++ h_uri r.

(** [Pair.hap_fwd_req] keeps the URI and the field section. *)
Definition hap_view (r : hreq) : bytes * bytes := (h_host r, h_uri r).

(** The target URI (RFC 9112 §3.3). *)
Definition hap_target (r : hreq) : bytes :=
  if h_abs r then h_uri r else h_scheme r ++ s_colon_slashes ++ h_host r ++ h_uri r.

Definition hap_ok (r : hreq) : Prop :=
  h_abs r = false /\ no_slash (h_host r) = true /\ slash_first (h_uri r) = true.

Theorem hap_key_sound : KeySound hap_key hap_view hap_ok.
Proof.
  intros r1 r2 (Ha1 & Hh1 & Hu1) (Ha2 & Hh2 & Hu2) Hk. unfold hap_key in Hk. rewrite Ha1, Ha2 in Hk.
  apply app_inv_head in Hk. destruct (split_slash _ _ _ _ Hh1 Hh2 Hu1 Hu2 Hk) as [E1 E2].
  unfold hap_view. rewrite E1, E2. reflexivity.
Qed.

(** Same key and same scheme: same target URI. *)
Theorem hap_key_target r1 r2 :
  hap_ok r1 -> hap_ok r2 -> hap_key r1 = hap_key r2 -> h_scheme r1 = h_scheme r2 -> hap_target r1 = hap_target r2.
Proof.
  intros H1 H2 Hk Hs. pose proof (hap_key_sound r1 r2 H1 H2 Hk) as E. unfold hap_view in E.
  injection E as E1 E2. destruct H1 as [Ha1 _], H2 as [Ha2 _].
  unfold hap_target. rewrite Ha1, Ha2, Hs, E1, E2. reflexivity.
Qed.

Definition h_abs_q : hreq := mkHq (s2b "http") (s2b "a.example") (s2b "https://a.example/x") true.
Definition h_org_q : hreq := mkHq (s2b "http") (s2b "a.example") (s2b "/x") false.
Definition h_tls_q : hreq := mkHq (s2b "https") (s2b "a.example") (s2b "/x") false.

(** An absolute-form request and an origin-form one share a key; the
    origin reads two targets, and on a plain connection two target URIs
    (https://a.example/x and http://a.example/x). *)
Theorem hap_key_abs_collide :
  hap_key h_abs_q = hap_key h_org_q /\ hap_view h_abs_q <> hap_view h_org_q /\
  hap_target h_abs_q <> hap_target h_org_q.
Proof. vm_compute. repeat split; discriminate. Qed.

(** Origin-form requests on http and https connections share a key: one
    key for two target URIs (RFC 9111 §4).  An origin that answers plain
    http with a redirect to https gives a response that is then served on
    https. *)
Theorem hap_key_dev_scheme :
  hap_ok h_org_q /\ hap_ok h_tls_q /\ hap_key h_org_q = hap_key h_tls_q /\ hap_target h_org_q <> hap_target h_tls_q.
Proof. vm_compute. repeat split; discriminate. Qed.

(** The Host proviso: a Host with '/' moves bytes between Host and path. *)
Definition h_sl1 : hreq := mkHq (s2b "https") (s2b "a.example/x") (s2b "/y") false.
Definition h_sl2 : hreq := mkHq (s2b "https") (s2b "a.example") (s2b "/x/y") false.

Theorem hap_key_host_slash : hap_key h_sl1 = hap_key h_sl2 /\ hap_view h_sl1 <> hap_view h_sl2.
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.
