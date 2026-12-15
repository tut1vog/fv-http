(** * nginx in front of nginx: request smuggling, refined

    [Pair.pair_ngx_ngx] and [ReqFwdDev.pair_dev_ngx_ngx] already compose
    nginx with itself, for the default forwarding model, with the back
    end reading the whole connection as one string of bytes.  This file
    refines that composition the way [NgxTomcat] and [NgxNode] refine
    nginx + Tomcat and nginx + Node.js:

    - *Configurations.*  The front end is [NgxTomcat.ngx_fwd_set]:
      [Pair.ngx_fwd] with [proxy_set_header] lines on top, so the default
      configuration ([Connection: close]), keep-alive ([Connection ""],
      not sent), WebSocket ([Connection: upgrade], [Upgrade:
      $http_upgrade]) and any extra header that is not a framing header
      are one class ([ngx_front_x]).  It is widened along the two axes of
      [ReqFwdDev]: field values with retained CTL octets, and targets
      beyond RFC 3986 ([slash_safe], treated as an opaque word by the
      back end, [ReqFwdDev.ngx_req_twin]).
    - *Reads.*  The back end is nginx's read loop ([ngx_rd]): on each read
      it appends to its buffer and parses from the start of the request
      ([ngx_http_read_request_header] / [ngx_http_alloc_large_header_buffer]
      keep the partial request; after a request the bytes already read
      stay in [hc->busy] for the next one, [ngx_http_set_keepalive]).  The
      key fact is [ngx_req_ext]: when nginx's request parser accepts a
      buffer, it accepts every extension of it with the same request and
      the extension appended to the remainder.  So a request nginx takes
      from a partial buffer is the request it takes from the whole
      connection, and no split into reads can change what it hands on.
    - *Early responses.*  Two kinds.  The back end answers before reading
      the body: nginx either discards the body ([ngx_http_discard_request_body],
      which reads it by its framing, the same as reading it) or, when it
      was reading the body unbuffered, sets [r->keepalive = 0] and
      closes ([ngx_http_finalize_connection], [r->reading_body]); [early]
      in [ngx_rd] picks the requests where it closes.  The front end stops
      sending the body after an early answer: with [proxy_request_buffering
      off] it reuses an upstream connection only if [u->request_body_sent]
      ([ngx_http_upstream_free_keepalive_peer]), so the cut request is the
      last; [tail_ok] is that cut request.
    - *Tunnels.*  After a 101 the back end hands the bytes it has already
      read past the request to the tunnel ([ngx_http_upstream_process_upgraded]
      uses [r->header_in] when [header_in->last > header_in->pos]), so its
      tunnel starts at the boundary in every read split.

    Results:

    - [ngx_req_ext], [ngx_req_cut]: the parser does not look past what it
      accepts, and accepts no strict prefix of a forwarded request.
    - [ngx_rd_prefix]: for any class of writes on which nginx is faithful,
      any read split, any choice of early closes, any switching decision
      shared by the two ends, and an optional cut request at the end, the
      back end hands on a prefix of the forwarded requests, and its tunnel
      (if any) is the bytes the front end tunnels.
    - [pair_ngx_ngx_x]: the configurations above, whole-connection view.
    - [pair_ngx_ngx_reads]: the same with reads, early closes and a cut
      request.
    - [pair_ngx_ws_ngx]: WebSocket configuration, with reads.
    - Where it fails, each computed on the models:
      [ngx_ngx_set_cl_smuggles] ([proxy_set_header Content-Length]),
      [ngx_ngx_set_te_refused] ([proxy_set_header Transfer-Encoding]
      alone: the back end refuses), [ngx_ngx_set_te_smuggles] (with
      [Content-Length ""] as well), [ngx_ngx_uri_var_smuggles] ([$uri] in
      [proxy_pass]: the decoded path carries CR LF onto the request line),
      [ngx_ngx_ka_101_smuggles] (keep-alive configuration, an upstream
      that answers 101 to a request without [Upgrade]). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec H1Ser FwdSer ReqFwd Pair ReqFwdDev
  NgxReqLine NgxHeaders NgxChunked NgxReq.
From FvHttp Require NgxTomcat Tunnel NgxUri.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The parser does not look past what it accepts *)

Lemma rrun_ext f : forall st x rl r, rrun f st x = LDone rl r ->
  forall f' z, f <= f' -> rrun f' st (x ++ z) = LDone rl (r ++ z).
Proof.
  induction f as [|f IH]; intros st x rl r H f' z Hf; [discriminate|].
  destruct f' as [|f']; [lia|].
  destruct x as [|ch x']; [discriminate|].
  cbn [rrun app] in *. destruct (rstep st ch) as [st'|m t maj mi|].
  - apply (IH _ _ _ _ H). lia.
  - unfold rfin in *. destruct (_ && _); [discriminate|]. injection H as <- <-. reflexivity.
  - discriminate.
Qed.

Lemma ngx_reqline_ext x rl r z : ngx_reqline x = LDone rl r -> ngx_reqline (x ++ z) = LDone rl (r ++ z).
Proof.
  unfold ngx_reqline. intros H. apply (rrun_ext _ _ _ _ _ H). rewrite length_app. lia.
Qed.

Lemma hrun_ext f : forall st x fs r, hrun f st x = HDone fs r ->
  forall f' z, f <= f' -> hrun f' st (x ++ z) = HDone fs (r ++ z).
Proof.
  induction f as [|f IH]; intros st x fs r H f' z Hf; [discriminate|].
  destruct f' as [|f']; [lia|].
  destruct x as [|ch x']; [discriminate|].
  cbn [hrun app] in *. destruct (NgxHeaders.hstep st ch) as [st'|n inv v| |].
  - apply (IH _ _ _ _ H). lia.
  - unfold emit in *. destruct (hrun f HStart x') as [fs0 r0| |] eqn:E.
    + rewrite (IH _ _ _ _ E f' z ltac:(lia)).
      destruct inv; injection H as <- <-; reflexivity.
    + destruct inv; discriminate.
    + destruct inv; discriminate.
  - injection H as <- <-. reflexivity.
  - discriminate.
Qed.

Lemma ngx_headers_ext x fs r z : ngx_headers x = HDone fs r -> ngx_headers (x ++ z) = HDone fs (r ++ z).
Proof.
  unfold ngx_headers. intros H. apply (hrun_ext _ _ _ _ _ H). rewrite length_app. lia.
Qed.

Lemma ngx_run_ext lim f : forall st size x b r, ngx_run lim f st size x = NDone b r ->
  forall f' z, f <= f' -> ngx_run lim f' st size (x ++ z) = NDone b (r ++ z).
Proof.
  induction f as [|f IH]; intros st size x b r H f' z Hf; [discriminate|].
  destruct f' as [|f']; [lia|].
  destruct st; cbn [ngx_run] in *;
    try (destruct x as [|ch x']; [destruct (size_cap lim <? size); discriminate|];
         cbn [app]; destruct (ngx_step lim _ size ch) as [st' s'| |];
         [apply (IH _ _ _ _ _ H); lia|injection H as <- <-; reflexivity|discriminate]).
  destruct (length x <? size) eqn:El; [discriminate|].
  apply Nat.ltb_ge in El.
  replace (length (x ++ z) <? size) with false by (symmetry; apply Nat.ltb_ge; rewrite length_app; lia).
  rewrite skipn_app, firstn_app. replace (size - length x) with 0 by lia.
  rewrite skipn_O, firstn_O, app_nil_r.
  destruct (ngx_run lim f StAfterData 0 (skipn size x)) as [b0 r0| |] eqn:E; try discriminate.
  injection H as <- <-. rewrite (IH _ _ _ _ _ E f' z ltac:(lia)). reflexivity.
Qed.

Lemma ngx_chunked_ext lim x b r z : ngx_chunked lim x = NDone b r -> ngx_chunked lim (x ++ z) = NDone b (r ++ z).
Proof.
  unfold ngx_chunked. intros H. apply (ngx_run_ext _ _ _ _ _ _ _ H). rewrite length_app. lia.
Qed.

(** nginx's request parser accepts every extension of a buffer it
    accepts, with the same request, and the extension after the
    remainder. *)
Theorem ngx_req_ext lim x m t v fs b r c z :
  ngx_req lim x = NAccept m t v fs b r c -> ngx_req lim (x ++ z) = NAccept m t v fs b (r ++ z) c.
Proof.
  unfold ngx_req. destruct (ngx_reqline x) as [[[m0 t0] v0] x1| |] eqn:E1; try discriminate.
  rewrite (ngx_reqline_ext _ _ _ z E1).
  destruct (match rl_host m0 t0 with Some h => negb (validate_host h) | None => false end);
    [discriminate|].
  destruct (fst v0 =? 0).
  { intros H. injection H as <- <- <- <- <- <- <-. reflexivity. }
  destruct (ngx_headers x1) as [fs0 x2| |] eqn:E2; try discriminate.
  rewrite (ngx_headers_ext _ _ _ z E2).
  destruct (handle_all nix0 fs0) as [s|]; [|discriminate].
  repeat match goal with
         | |- (if ?c then _ else _) = _ -> _ => destruct c; [discriminate|]
         end.
  destruct (n_te s) as [u|].
  - destruct (ngx_chunked lim x2) as [b0 r0| |] eqn:E3; try discriminate.
    rewrite (ngx_chunked_ext _ _ _ _ z E3). intros H. injection H as <- <- <- <- <- <- <-. reflexivity.
  - destruct (match n_cl s with Some u => Some (atoof u) | None => None end) as [[kn|]|].
    + destruct (length x2 <? N.to_nat kn) eqn:El; [discriminate|].
      apply Nat.ltb_ge in El.
      replace (length (x2 ++ z) <? N.to_nat kn) with false
        by (symmetry; apply Nat.ltb_ge; rewrite length_app; lia).
      rewrite firstn_app, skipn_app. replace (N.to_nat kn - length x2) with 0 by lia.
      rewrite firstn_O, skipn_O, app_nil_r.
      intros H. injection H as <- <- <- <- <- <- <-. reflexivity.
    + intros H. injection H as <- <- <- <- <- <- <-. reflexivity.
    + intros H. injection H as <- <- <- <- <- <- <-. reflexivity.
Qed.

(** Hence nginx accepts no strict prefix of a request it reads faithfully:
    if it accepted one, it would accept the whole write with a non-empty
    remainder. *)
Lemma ngx_req_cut P lim w a s :
  faithful_on P (be_ngx lim) -> P w -> qw_bytes w = a ++ s -> s <> [] ->
  forall m t v fs b r c, ngx_req lim a <> NAccept m t v fs b r c.
Proof.
  intros [_ Hf] Hw Ha Hs m t v fs b r c E.
  apply (ngx_req_ext _ _ _ _ _ _ _ _ _ s) in E.
  specialize (Hf w [] Hw). unfold be_ngx in Hf. rewrite app_nil_r, Ha, E in Hf.
  destruct Hf as (_ & _ & _ & Hr). apply (f_equal (@length _)) in Hr.
  rewrite length_app in Hr. destruct s; [congruence|cbn in Hr; lia].
Qed.

(** What may follow the last complete request: nothing, or the start of
    one more write that the front end cut short and then closed. *)
Definition tail_ok (P : qwrite -> Prop) (a : bytes) : Prop :=
  a = [] \/ exists w s, P w /\ qw_bytes w = a ++ s /\ s <> [].

Lemma tail_noacc P lim a : faithful_on P (be_ngx lim) -> tail_ok P a ->
  forall a1 a2, a = a1 ++ a2 -> forall m t v fs b r c, ngx_req lim a1 <> NAccept m t v fs b r c.
Proof.
  intros Hf [->|(w & s & Hw & Ha & Hs)] a1 a2 E.
  - symmetry in E. apply app_eq_nil in E as [-> _]. intros. discriminate.
  - apply (ngx_req_cut P lim w a1 (a2 ++ s) Hf Hw).
    + rewrite Ha, E, app_assoc. reflexivity.
    + destruct a2; [exact Hs|discriminate].
Qed.

(** ** nginx's read loop *)

Definition view := (bytes * bytes * bytes)%type.

(** One request: append reads until the parser decides.  On a request
    that the back end switches ([sw], a 101 to a request it upgrades),
    the rest of the buffer and every later read is the tunnel.  On a
    request with [Connection: close] ([c]) or one answered early and
    closed ([early]), it stops.  Otherwise [k] reads on from the
    remainder. *)
Fixpoint ngx_feed (lim : nat) (early : bytes -> bytes -> bool) (sw : view -> bool)
  (k : bytes -> list bytes -> list view * option bytes) (buf : bytes) (reads : list bytes)
  {struct reads} : list view * option bytes :=
  match ngx_req lim buf with
  | NAccept m t _ _ b r c =>
      if sw (m, t, b) then ([(m, t, b)], Some (r ++ concat reads))
      else if c || early m t then ([(m, t, b)], None)
      else let (vs, tun) := k r reads in ((m, t, b) :: vs, tun)
  | NErr => ([], None)
  | NMore =>
      match reads with
      | [] => ([], None)
      | x :: reads' => ngx_feed lim early sw k (buf ++ x) reads'
      end
  end.

Fixpoint ngx_rd (lim : nat) (early : bytes -> bytes -> bool) (sw : view -> bool) (fuel : nat)
  (buf : bytes) (reads : list bytes) : list view * option bytes :=
  match fuel with
  | 0 => ([], None)
  | S f => ngx_feed lim early sw (ngx_rd lim early sw f) buf reads
  end.

Lemma ngx_feed_eq lim early sw k buf reads :
  ngx_feed lim early sw k buf reads =
  match ngx_req lim buf with
  | NAccept m t _ _ b r c =>
      if sw (m, t, b) then ([(m, t, b)], Some (r ++ concat reads))
      else if c || early m t then ([(m, t, b)], None)
      else let (vs, tun) := k r reads in ((m, t, b) :: vs, tun)
  | NErr => ([], None)
  | NMore =>
      match reads with
      | [] => ([], None)
      | x :: reads' => ngx_feed lim early sw k (buf ++ x) reads'
      end
  end.
Proof. destruct reads; reflexivity. Qed.

(** What the front end puts on the connection: the forwarded requests up
    to the first one both ends switch on, then the tunnel bytes [z]; if
    none switches, the cut request [a] at the end. *)
Fixpoint conn (sw : view -> bool) (ws : list qwrite) (z a : bytes) : bytes :=
  match ws with
  | [] => a
  | w :: ws' => qw_bytes w ++ (if sw (qw_view w) then z else conn sw ws' z a)
  end.

Fixpoint reqs (sw : view -> bool) (ws : list qwrite) : list qwrite :=
  match ws with
  | [] => []
  | w :: ws' => w :: (if sw (qw_view w) then [] else reqs sw ws')
  end.

Lemma conn_nosw ws z a : conn (fun _ => false) ws z a = qstream ws ++ a.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn. rewrite IH, app_assoc. reflexivity. Qed.

Lemma reqs_nosw ws : reqs (fun _ => false) ws = ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma conn_tunnel status ws z :
  conn (fun v => status v =? 101) ws z [] = Tunnel.fwd_conn Tunnel.ftun_rfc status ws z.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma reqs_tunnel status ws :
  reqs (fun v => status v =? 101) ws = Tunnel.fwd_reqs Tunnel.ftun_rfc status ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Theorem ngx_rd_prefix (P : qwrite -> Prop) lim early sw fuel z a :
  faithful_on P (be_ngx lim) -> tail_ok P a ->
  forall ws buf (reads : list bytes), Forall P ws -> buf ++ concat reads = conn sw ws z a ->
  exists k, k <= length (reqs sw ws) /\
    fst (ngx_rd lim early sw fuel buf reads) = map qw_view (firstn k (reqs sw ws)) /\
    (forall tun, snd (ngx_rd lim early sw fuel buf reads) = Some tun -> tun = z).
Proof.
  intros Hfa Ht. induction fuel as [|fuel IH]; intros ws buf reads Hws Hc.
  - exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
  - cbn [ngx_rd]. revert buf Hc. induction reads as [|x reads IHr]; intros buf Hc.
    + rewrite ngx_feed_eq.
      destruct (ngx_req lim buf) as [m t v fs b r c| |] eqn:E.
      2,3: exists 0; split; [lia|]; split; [reflexivity|]; intros tun H; discriminate H.
      destruct ws as [|w ws'].
      { cbn [conn concat] in Hc. rewrite app_nil_r in Hc.
        exfalso. exact (tail_noacc P lim a Hfa Ht buf [] ltac:(rewrite app_nil_r; symmetry; exact Hc)
                          _ _ _ _ _ _ _ E). }
      inversion Hws as [|? ? Hw Hws']; subst.
      cbn [conn concat] in Hc. rewrite app_nil_r in Hc.
      destruct Hfa as [Hn Hf]. pose proof (Hf w (if sw (qw_view w) then z else conn sw ws' z a) Hw) as Hs.
      unfold be_ngx in Hs. rewrite <- Hc, E in Hs. destruct Hs as (-> & -> & -> & Hr).
      cbn [concat]. rewrite app_nil_r.
      change (qw_m w, qw_t w, qw_body w) with (qw_view w).
      cbn [reqs]. destruct (sw (qw_view w)) eqn:Es.
      * exists 1. cbn. split; [lia|]. split; [reflexivity|]. intros tun H. injection H as <-. exact Hr.
      * destruct (c || early (qw_m w) (qw_t w)).
        -- exists 1. cbn. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
        -- destruct (IH ws' r [] Hws' ltac:(rewrite app_nil_r; exact Hr)) as (k & Hk & Hv & Htn).
           revert Hv Htn. destruct (ngx_rd lim early sw fuel r []) as [vs tun']. intros Hv Htn.
           exists (S k). cbn [length firstn map fst snd] in *. split; [lia|].
           split; [rewrite Hv; reflexivity|exact Htn].
    + rewrite ngx_feed_eq.
      destruct (ngx_req lim buf) as [m t v fs b r c| |] eqn:E.
      3: { apply IHr. rewrite <- app_assoc. exact Hc. }
      2: exists 0; split; [lia|]; split; [reflexivity|]; intros tun H; discriminate H.
      apply (ngx_req_ext _ _ _ _ _ _ _ _ _ (concat (x :: reads))) in E.
      destruct ws as [|w ws'].
      { exfalso. cbn [conn] in Hc. destruct Hfa as [Hn Hf].
        apply (tail_noacc P lim a (conj Hn Hf) Ht (buf ++ concat (x :: reads)) [] ltac:(rewrite app_nil_r; exact (eq_sym Hc))
                 _ _ _ _ _ _ _ E). }
      inversion Hws as [|? ? Hw Hws']; subst.
      cbn [conn] in Hc.
      destruct Hfa as [Hn Hf]. pose proof (Hf w (if sw (qw_view w) then z else conn sw ws' z a) Hw) as Hs.
      unfold be_ngx in Hs. rewrite <- Hc, E in Hs. destruct Hs as (-> & -> & -> & Hr).
      change (qw_m w, qw_t w, qw_body w) with (qw_view w).
      cbn [reqs]. destruct (sw (qw_view w)) eqn:Es.
      * exists 1. cbn [length firstn map fst snd]. split; [lia|]. split; [reflexivity|].
        intros tun H. injection H as <-. exact Hr.
      * destruct (c || early (qw_m w) (qw_t w)).
        -- exists 1. cbn [length firstn map fst snd]. split; [lia|]. split; [reflexivity|].
           intros tun H. discriminate H.
        -- destruct (IH ws' r (x :: reads) Hws' Hr) as (k & Hk & Hv & Htn).
           revert Hv Htn. destruct (ngx_rd lim early sw fuel r (x :: reads)) as [vs tun']. intros Hv Htn.
           exists (S k). cbn [length firstn map fst snd] in *. split; [lia|].
           split; [rewrite Hv; reflexivity|exact Htn].
Qed.

(** ** nginx's writer: configurations and deviations together

    [NgxTomcat.ngx_fwd_set] puts [proxy_set_header] lines (no framing
    header among them, [NgxTomcat.set_ok]) in front of [Pair.ngx_fwd];
    the request line and the client's fields obey the widened side
    condition of [ReqFwdDev] (CTL octets kept in field values, an opaque
    [slash_safe] target). *)
Definition ngx_front_x (w : qwrite) : Prop :=
  exists ex hostv buffering part m t fs chunked body,
    w = NgxTomcat.ngx_fwd_set ex hostv buffering part m t fs chunked body /\
    NgxTomcat.set_ok ex = true /\
    ngx_front_dev (ngx_fwd hostv buffering part m t fs chunked body).

Lemma ngx_front_x_ok w : ngx_front_x w -> qw_ok_dev w.
Proof.
  intros (ex & hostv & buffering & part & m & t & fs & chunked & body & -> & Hs & Hc).
  destruct (ngx_front_dev_ok _ Hc) as (Hx & Hq & Hfr).
  unfold NgxTomcat.ngx_fwd_set. set (w := ngx_fwd hostv buffering part m t fs chunked body) in *.
  split; [exact Hx|]. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body]. split.
  - revert Hq. unfold qser_ok_dev. rewrite !andb_true_iff. intros [[[[H1 H2] H3] H4] H5].
    repeat split; try assumption.
    + rewrite forallb_app. apply andb_true_iff. split; [|exact H3].
      apply andb_true_iff in Hs as [Hs _]. exact Hs.
    + unfold host_ok in *. rewrite (NgxTomcat.fv_set ex _ s_host Hs eq_refl). exact H4.
  - destruct (qw_fr w) as [|cs tr]; cbn [qfr_ok] in *.
    + rewrite (NgxTomcat.fv_set ex _ s_transfer_encoding Hs eq_refl).
      unfold cl_ok in *. rewrite (NgxTomcat.fv_set ex _ s_content_length Hs eq_refl). exact Hfr.
    + rewrite (NgxTomcat.fv_set ex _ s_transfer_encoding Hs eq_refl),
              (NgxTomcat.fv_set ex _ s_content_length Hs eq_refl).
      exact Hfr.
Qed.

Lemma faithful_x lim : faithful_on ngx_front_x (be_ngx lim).
Proof. apply (faithful_on_mono ngx_front_x qw_ok_dev); [exact ngx_front_x_ok|apply faithful_dev_ngx]. Qed.

(** The earlier front-end classes are inside: [Pair.ngx_front] (the PR 86
    model), [ReqFwdDev.ngx_front_dev], and [NgxTomcat.ngx_front_set]. *)
Lemma ngx_front_dev_x w : ngx_front_dev w -> ngx_front_x w.
Proof.
  intros Hc. pose proof Hc as (hostv & buffering & part & m & t & fs & chunked & body & -> & _).
  exists [], hostv, buffering, part, m, t, fs, chunked, body. split; [|split; [reflexivity|exact Hc]].
  unfold NgxTomcat.ngx_fwd_set. destruct (ngx_fwd _ _ _ _ _ _ _ _). reflexivity.
Qed.

Lemma ngx_front_x_wider w : ngx_front w -> ngx_front_x w.
Proof. intros H. apply ngx_front_dev_x, ngx_front_dev_wider, H. Qed.

Lemma ngx_front_set_x w : NgxTomcat.ngx_front_set w -> ngx_front_x w.
Proof.
  intros (ex & hostv & buffering & part & m & t & fs & chunked & body & -> & Hs & Hc).
  exists ex, hostv, buffering, part, m, t, fs, chunked, body. split; [reflexivity|split; [exact Hs|]].
  destruct Hc as (hostv' & buffering' & part' & m' & t' & fs' & chunked' & body' & E & Hok & _ & Hp).
  exists hostv', buffering', part', m', t', fs', chunked', body'. auto.
Qed.

(** The configurations, as [set_ok] instances: default ([Connection:
    close]), keep-alive ([Connection ""], not sent), WebSocket. *)
Lemma cfg_default : NgxTomcat.set_ok [NgxTomcat.conn_f (s2b "close")] = true.
Proof. exact NgxTomcat.set_ok_close. Qed.
Lemma cfg_keepalive : NgxTomcat.set_ok [] = true.
Proof. reflexivity. Qed.
Lemma cfg_ws uv : field_ok_ctl (NgxTomcat.upg_f uv) = true ->
  NgxTomcat.set_ok [NgxTomcat.conn_f (s2b "upgrade"); NgxTomcat.upg_f uv] = true.
Proof. exact (NgxTomcat.set_ok_ws uv). Qed.

(** ** The pair theorems *)

(** Whole connection, any configuration in the class. *)
Theorem pair_ngx_ngx_x lim fuel ws :
  Forall ngx_front_x ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. intros H. exact (be_stream_prefix_on _ _ fuel ws (faithful_x lim) H). Qed.

(** Any read split, any early closes, and the last request possibly cut
    short by the front end: the back end hands on a prefix of the
    forwarded requests. *)
Theorem pair_ngx_ngx_reads lim early fuel ws a reads :
  Forall ngx_front_x ws -> tail_ok ngx_front_x a -> concat reads = qstream ws ++ a ->
  exists k, k <= length ws /\
    fst (ngx_rd lim early (fun _ => false) fuel [] reads) = map qw_view (firstn k ws).
Proof.
  intros Hws Ht Hc.
  destruct (ngx_rd_prefix ngx_front_x lim early (fun _ => false) fuel [] a (faithful_x lim) Ht ws [] reads Hws
              ltac:(rewrite conn_nosw; exact Hc)) as (k & Hk & Hv & _).
  rewrite reqs_nosw in Hk, Hv. exists k. auto.
Qed.

(** WebSocket configuration ([proxy_set_header Upgrade $http_upgrade],
    [Connection "upgrade"]).  The front end tunnels after a 101 when the
    client asked to upgrade; it forwarded [Upgrade] exactly then, so the
    back end (which tunnels after a 101 when its request had [Upgrade],
    [ngx_http_proxy_process_status_line]) switches on the same requests.
    On a 101 neither tunnels, the front end sets [u->keepalive = 0] and
    closes: nothing follows, [z] is empty.  [status] is the status the
    back end answers with, 101 only on requests it tunnels.  In every read
    split the back end hands on a prefix of the forwarded requests and its
    tunnel is exactly the bytes the front end tunnels. *)
Theorem pair_ngx_ws_ngx lim early status fuel ws z reads :
  Forall ngx_front_x ws -> concat reads = Tunnel.fwd_conn Tunnel.ftun_rfc status ws z ->
  exists k, k <= length (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws) /\
    fst (ngx_rd lim early (fun v => status v =? 101) fuel [] reads) =
      map qw_view (firstn k (Tunnel.fwd_reqs Tunnel.ftun_rfc status ws)) /\
    (forall tun, snd (ngx_rd lim early (fun v => status v =? 101) fuel [] reads) = Some tun -> tun = z).
Proof.
  intros Hws Hc. rewrite <- reqs_tunnel.
  apply (ngx_rd_prefix ngx_front_x lim early _ fuel z [] (faithful_x lim) (or_introl eq_refl) ws [] reads Hws).
  rewrite conn_tunnel. exact Hc.
Qed.

(** ** Where it fails *)

Definition lim0 : nat := NgxReq.lim0.
Definition no_early : bytes -> bytes -> bool := fun _ _ => false.
Definition no_sw : view -> bool := fun _ => false.
Definition hb : field := host_hdr (s2b "b").
Definition cclose : field := NgxTomcat.conn_f (s2b "close").
Definition admin : bytes := NgxReq.req_of ["GET /admin HTTP/1.1"; "Host: b"] [].

Definition rd1 (x : bytes) : list view := fst (ngx_rd lim0 no_early no_sw 4 [] [x]).

(** [proxy_set_header Content-Length 0] with a body ([NgxTomcat.cl0_write]):
    in the keep-alive configuration the back end reads the body as a
    request nginx never forwarded.  In the default configuration the
    forwarded request carries [Connection: close] in the same header
    section as the bad [Content-Length]: the back end stops after the
    request and never reads the body as one. *)
Definition cl0_ka : qwrite := mkQw hex (s2b "POST") (s2b "/p") [hb; (s2b "Content-Length", s2b "0")] QLen admin.
Definition cl0_close : qwrite :=
  mkQw hex (s2b "POST") (s2b "/p") [hb; (s2b "Content-Length", s2b "0"); cclose] QLen admin.

Theorem ngx_ngx_set_cl_smuggles :
  rd1 (qw_bytes cl0_ka) = [(s2b "POST", s2b "/p", []); (s2b "GET", s2b "/admin", [])] /\
  rd1 (qw_bytes cl0_close) = [(s2b "POST", s2b "/p", [])] /\
  NgxTomcat.set_ok [(s2b "Content-Length", s2b "0")] = false.
Proof. split; [|split]; vm_compute; reflexivity. Qed.

(** [proxy_set_header Transfer-Encoding chunked] alone: nginx still
    writes [Content-Length: $proxy_internal_body_length], and the back
    end refuses a request with both (400).  With [proxy_set_header
    Content-Length ""] as well, the body goes out unencoded under
    [Transfer-Encoding: chunked], and a body that starts with a last
    chunk smuggles the rest. *)
Definition te_body : bytes := s2b "0" ++ NgxReq.crlf ++ NgxReq.crlf ++ admin.
Definition te_both : qwrite :=
  mkQw hex (s2b "POST") (s2b "/p")
       [hb; (s2b "Content-Length", dec (length te_body)); (s2b "Transfer-Encoding", s2b "chunked")] QLen te_body.
Definition te_only : qwrite :=
  mkQw hex (s2b "POST") (s2b "/p") [hb; (s2b "Transfer-Encoding", s2b "chunked")] QLen te_body.

Theorem ngx_ngx_set_te_refused :
  rd1 (qw_bytes te_both) = [] /\
  NgxTomcat.set_ok [(s2b "Transfer-Encoding", s2b "chunked")] = false.
Proof. split; vm_compute; reflexivity. Qed.

Theorem ngx_ngx_set_te_smuggles :
  rd1 (qw_bytes te_only) = [(s2b "POST", s2b "/p", []); (s2b "GET", s2b "/admin", [])].
Proof. vm_compute. reflexivity. Qed.

(** [proxy_pass http://b$uri] (or any variable holding [$uri]): with
    variables, [ngx_http_proxy_create_key] / [create_request] copy
    [ctx->vars.uri] as it is (the [plcf->proxy_lengths] branch), and
    [$uri] is the decoded, normalized path ([NgxUri.ngx_norm]).  "%0D%0A"
    in the client's target becomes CR LF on the forwarded request line.
    The front end accepts the client's request; the forwarded target is
    not [slash_safe]; the back end reads a second request, even in the
    default configuration, because the [Connection: close] nginx writes
    lands in the injected request's header section. *)
Definition uri_t : bytes :=
  s2b "/a%20HTTP/1.1%0D%0AHost:%20b%0D%0A%0D%0AGET%20/admin".
Definition uri_req : bytes := NgxReq.req_of ["GET /a%20HTTP/1.1%0D%0AHost:%20b%0D%0A%0D%0AGET%20/admin HTTP/1.1"; "Host: a"] [].
Definition uri_dec : bytes :=
  s2b "/a HTTP/1.1" ++ NgxReq.crlf ++ s2b "Host: b" ++ NgxReq.crlf ++ NgxReq.crlf ++ s2b "GET /admin".
Definition uri_write : qwrite := mkQw hex (s2b "GET") uri_dec [hb; cclose] QLen [].

Theorem ngx_ngx_uri_var_smuggles :
  match ngx_req lim0 uri_req with NAccept m t _ _ _ r _ => Some (m, t, r) | _ => None end =
    Some (s2b "GET", uri_t, []) /\
  NgxUri.ngx_norm uri_t = NgxUri.NOk uri_dec None /\
  slash_safe uri_dec = false /\
  rd1 (qw_bytes uri_write) = [(s2b "GET", s2b "/a", []); (s2b "GET", s2b "/admin", [])].
Proof. split; [|split; [|split]]; vm_compute; reflexivity. Qed.

(** Without variables, [proxy_pass] with a URI part escapes the path
    ([NgxUri.ngx_escape_safe]): no SP or CTL reaches the request line. *)

(** Keep-alive configuration, an upstream application that answers 101 to
    a request without [Upgrade] (a status the client can choose, the
    known WebSocket smuggling setup).  The client sent [Upgrade]; the
    front end does not forward it (the keep-alive configuration keeps
    [Upgrade] in [ngx_req_hidden]) but still tunnels on the 101, since
    [u->upgrade] follows the client's request.  The back end did not get
    [Upgrade], passes the 101 on without tunneling and, the connection
    being keep-alive, reads the client's tunnel bytes as a request.  In
    the default configuration the forwarded request carries [Connection:
    close] and the back end stops. *)
Definition st_ka : qwrite := mkQw hex (s2b "GET") (s2b "/s") [hb] QLen [].
Definition st_close : qwrite := mkQw hex (s2b "GET") (s2b "/s") [hb; cclose] QLen [].

Theorem ngx_ngx_ka_101_smuggles :
  Tunnel.has_upgrade (qw_fs st_ka) = false /\
  existsb (bytes_eqb (s2b "upgrade")) ngx_req_hidden = true /\
  rd1 (qw_bytes st_ka ++ admin) = [(s2b "GET", s2b "/s", []); (s2b "GET", s2b "/admin", [])] /\
  rd1 (qw_bytes st_close ++ admin) = [(s2b "GET", s2b "/s", [])].
Proof. split; [|split; [|split]]; vm_compute; reflexivity. Qed.
