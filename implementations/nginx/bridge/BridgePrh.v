(** * nginx's checks after the header section: the fv-http model is what the C code computes

    Two models of [ngx_http_process_request_header] (nginx 1.31.10,
    src/http/ngx_http_request.c) exist:
    - the chain of checks in [NgxReq.ngx_req] between [handle_all] and the
      body (fv-http), read from the source by hand; [fv_prh] below is that
      chain, and [ngx_req_prh] shows [ngx_req] takes its decision from it;
    - [SpecPrhHeader.spec_process_request_header] (fv-nginx, pinned in
      [bridge/nginx/]), which the VST proof
      [Verif_prh_header.body_ngx_http_process_request_header] shows the
      compiled C function computes: its return value, and the
      [content_length_n] and [chunked] it leaves in [r->headers_in].

    [prh_bridge]: for the request line's method and version and the header
    state the handlers leave ([NgxReq.nix]), the two agree: fv-http refuses
    exactly when the C function returns [NGX_ERROR], and when it accepts,
    the body framing fv-http uses (chunked, a length, or none) is the one
    the C function leaves in [content_length_n] and [chunked].  The
    hypotheses are the default configuration fv-http models
    ([allow_connect] off) and that [ngx_http_set_virtual_server] succeeds
    when it is called (it is called only when no host was found, and then
    picks the default server; fv-http does not model virtual servers).

    The inputs line up with the other bridges: the method code is
    [ReqLineStep.mval] of the method bytes, which [BridgeReqLine.reqline_bridge]
    shows is [r->method]; the version is [1000 + minor], which the same
    theorem shows is [r->http_version] ([reqline_major]: the major version
    is 1 once HTTP/0.9 is set aside); the Host, Content-Length and
    Transfer-Encoding values are the ones the header handlers store. *)

From Stdlib Require Import String List Bool Arith Lia ZArith NArith.
From compcert.lib Require Integers.
From FvHttp Require Import Bytes.
From FvHttp Require NgxReqLine NgxHeaders NgxChunked NgxReq.
From NginxFV Require SpecPrhHeader SpecRequestLine.
From FvNgxBridge Require Import ReqLineStep.
Import ListNotations.
Local Open Scope list_scope.

Module P := NginxFV.SpecPrhHeader.
Module R := FvHttp.NgxReq.
Module N := FvHttp.NgxReqLine.

(** ** Bytes on the two sides *)

Definition cbyte (b : byte) : Integers.Byte.int := Integers.Byte.repr (Z.of_nat (Byte.to_nat b)).
Definition cbs (u : bytes) : list Integers.Byte.int := map cbyte u.

Lemma unsigned_cbyte b : Integers.Byte.unsigned (cbyte b) = Z.of_nat (bnat b).
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma digit_z b : N.is_digit b = ((48 <=? Z.of_nat (bnat b)) && (Z.of_nat (bnat b) <=? 57))%Z.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma max_signed_val : Integers.Int64.max_signed = 9223372036854775807%Z.
Proof. vm_compute. reflexivity. Qed.

(** ** [ngx_atoof] *)

Lemma atoof_go_dec u : forall acc,
  P.parse_dec_aux (Z.of_N acc) (cbs u) = option_map Z.of_N (R.atoof_go acc u).
Proof.
  induction u as [|b u IH]; intro acc; [reflexivity|].
  cbn [cbs map P.parse_dec_aux R.atoof_go].
  rewrite unsigned_cbyte, <- digit_z.
  destruct (N.is_digit b) eqn:D; [|reflexivity]. cbn [negb].
  assert (Hb : 48 <= bnat b <= 57).
  { rewrite digit_z in D. apply andb_true_iff in D as [D1 D2].
    apply Z.leb_le in D1, D2. lia. }
  set (v := (acc * 10 + N.of_nat (bnat b - 48))%N).
  assert (Hv : (Z.of_N acc * 10 + (Z.of_nat (bnat b) - 48))%Z = Z.of_N v).
  { unfold v. rewrite N2Z.inj_add, N2Z.inj_mul, nat_N_Z, Nat2Z.inj_sub by lia. reflexivity. }
  rewrite Hv, max_signed_val.
  replace (Z.of_N v <=? 9223372036854775807)%Z with (negb (R.max_off <? v)%N).
  - destruct (R.max_off <? v)%N; [reflexivity|]. apply IH.
  - unfold R.max_off. apply eq_true_iff_eq. rewrite negb_true_iff, N.ltb_ge, Z.leb_le. lia.
Qed.

Lemma spec_atoof_eq u :
  P.spec_atoof (cbs u) = match R.atoof u with Some n => Z.of_N n | None => (-1)%Z end.
Proof.
  destruct u as [|b u]; [reflexivity|].
  change (P.spec_atoof (cbs (b :: u)))
    with (match P.parse_dec_aux (Z.of_N 0) (cbs (b :: u)) with Some v => v | None => P.NGX_ERROR end).
  rewrite atoof_go_dec. unfold R.atoof. destruct (R.atoof_go 0 (b :: u)); reflexivity.
Qed.

(** ** "chunked", ignoring case *)

Lemma ascii_lower_cbyte b : P.ascii_lower (cbyte b) = Z.of_nat (bnat (lower_byte b)).
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma z_bnat_eqb x y : (Z.of_nat (bnat x) =? Z.of_nat (bnat y))%Z = byte_eqb x y.
Proof.
  apply eq_true_iff_eq. rewrite Z.eqb_eq, byte_eqb_eq. split; [|intros ->; reflexivity].
  intro H. apply Nat2Z.inj in H. unfold bnat in H.
  pose proof (Byte.of_to_nat x) as Ex. rewrite H, Byte.of_to_nat in Ex. congruence.
Qed.

Lemma ci_eq_gen u : forall s, Forall (fun c => lower_byte c = c) s ->
  P.bytes_ci_eq (cbs u) (cbs s) = bytes_eqb (lower u) s.
Proof.
  induction u as [|b u IH]; intros [|c s] Hs; try reflexivity.
  inversion Hs as [|? ? Hc Hs']; subst.
  cbn [cbs map P.bytes_ci_eq lower bytes_eqb].
  rewrite !ascii_lower_cbyte, Hc, z_bnat_eqb, IH by exact Hs'. reflexivity.
Qed.

Lemma ci_eq_len u s : P.bytes_ci_eq u s = true -> length u = length s.
Proof.
  revert s. induction u as [|b u IH]; intros [|c s] H; try discriminate; [reflexivity|].
  cbn in H. apply andb_true_iff in H as [_ H]. cbn. f_equal. apply IH, H.
Qed.

Lemma chunked_bytes_eq : P.chunked_bytes = cbs (R.s2b "chunked").
Proof. vm_compute. reflexivity. Qed.

Lemma is_chunked_eq u : P.is_chunked (cbs u) = R.ieq u (R.s2b "chunked").
Proof.
  unfold P.is_chunked, R.ieq. rewrite chunked_bytes_eq, ci_eq_gen by (repeat constructor).
  destruct (bytes_eqb (lower u) (R.s2b "chunked")) eqn:E; [|apply andb_false_r].
  rewrite andb_true_r. apply bytes_eqb_eq in E.
  assert (L : length (cbs u) = 7) by (unfold cbs, lower in *; rewrite length_map, <- (length_map lower_byte), E; reflexivity).
  rewrite L. reflexivity.
Qed.

(** ** The method code *)

Lemma in_trace n : In (n, SpecRequestLine.M_TRACE) SpecRequestLine.methods -> n = SpecRequestLine.str "TRACE"%string.
Proof.
  unfold SpecRequestLine.methods. cbn [In].
  intro H; repeat (destruct H as [H|H]; [injection H; intros; subst; first [reflexivity | discriminate]|]);
  contradiction.
Qed.

Lemma mval_trace_iff l : (mval l =? SpecRequestLine.M_TRACE)%Z = true <-> zs l = SpecRequestLine.str "TRACE"%string.
Proof.
  unfold mval. split.
  - destruct (SpecRequestLine.method_of (zs l)) as [w|] eqn:E; intro Hw; apply Z.eqb_eq in Hw; [|discriminate].
    subst w. destruct (lookup_val _ _ E) as (n & Hn & ->). apply in_trace, Hn.
  - intro H. rewrite H. reflexivity.
Qed.

Lemma mval_connect m : (mval m =? P.NGX_HTTP_CONNECT)%Z = bytes_eqb m (R.s2b "CONNECT").
Proof.
  apply eq_true_iff_eq. change P.NGX_HTTP_CONNECT with SpecRequestLine.M_CONNECT.
  rewrite mval_connect_iff, bytes_eqb_eq.
  replace (SpecRequestLine.str "CONNECT") with (zs (R.s2b "CONNECT")) by (vm_compute; reflexivity).
  split; [apply zs_inj|intros ->; reflexivity].
Qed.

Lemma mval_trace m : (mval m =? P.NGX_HTTP_TRACE)%Z = bytes_eqb m (R.s2b "TRACE").
Proof.
  apply eq_true_iff_eq. change P.NGX_HTTP_TRACE with SpecRequestLine.M_TRACE.
  rewrite mval_trace_iff, bytes_eqb_eq.
  replace (SpecRequestLine.str "TRACE") with (zs (R.s2b "TRACE")) by (vm_compute; reflexivity).
  split; [apply zs_inj|intros ->; reflexivity].
Qed.

(** ** The version *)

Lemma reqline_major x m t maj mi x' :
  N.ngx_reqline x = N.LDone (m, t, (maj, mi)) x' -> maj = 1 \/ (maj = 0 /\ mi = 9).
Proof.
  intro H. apply N.ngx_reqline_refines in H as (lead & c & eol & _ & _ & HL & _).
  inversion HL; subst; [left|right]; auto.
Qed.

(** ** The fv-http chain *)

Inductive pfr := PChunked | PLength (n : N) | PNone.

Definition fv_prh (m : bytes) (v : nat * nat) (s : R.nix) : option pfr :=
  if (match R.n_host s with None => true | Some _ => false end) && R.ver11 v then None
  else
  let cl := match R.n_cl s with Some u => Some (R.atoof u) | None => None end in
  if (match cl with Some None => true | _ => false end) then None
  else if (match R.n_te s with Some _ => true | None => false end) && negb (R.ver11 v) then None
  else if (match R.n_te s with Some u => negb (R.ieq u (R.s2b "chunked")) | None => false end) then None
  else if (match R.n_te s, R.n_cl s with Some _, Some _ => true | _, _ => false end) then None
  else if bytes_eqb m (R.s2b "CONNECT") || bytes_eqb m (R.s2b "TRACE") then None
  else Some (match R.n_te s, cl with
             | Some _, _ => PChunked
             | None, Some (Some kn) => PLength kn
             | None, _ => PNone
             end).

Definition keep_of (v : nat * nat) (s : R.nix) : bool :=
  if R.n_ctype s =? R.ctype_close then false
  else if R.n_ctype s =? R.ctype_keep then true
  else R.ver11 v.

(** [ngx_req] decides by [fv_prh]: once the request line, its host and the
    header section are through, the request is refused when [fv_prh]
    refuses, and otherwise its body is read the way [fv_prh] says. *)
Theorem ngx_req_prh lim x m t v x1 fs x2 s :
  N.ngx_reqline x = N.LDone (m, t, v) x1 ->
  match R.rl_host m t with Some h => negb (R.validate_host h) | None => false end = false ->
  (fst v =? 0) = false ->
  NgxHeaders.ngx_headers x1 = NgxHeaders.HDone fs x2 ->
  R.handle_all R.nix0 fs = Some s ->
  R.ngx_req lim x =
    match fv_prh m v s with
    | None => R.NErr
    | Some PChunked =>
        match NgxChunked.ngx_chunked lim x2 with
        | NgxChunked.NDone b r => R.NAccept m t v fs b r (negb (keep_of v s))
        | NgxChunked.NError => R.NErr
        | NgxChunked.NAgain => R.NMore
        end
    | Some (PLength kn) =>
        let k := N.to_nat kn in
        if length x2 <? k then R.NMore
        else R.NAccept m t v fs (firstn k x2) (skipn k x2) (negb (keep_of v s))
    | Some PNone => R.NAccept m t v fs [] x2 (negb (keep_of v s))
    end.
Proof.
  intros Hl Hh H09 Hhd Hs. unfold R.ngx_req. rewrite Hl, Hh, H09, Hhd, Hs.
  unfold fv_prh, keep_of.
  destruct (_ && R.ver11 v); [reflexivity|].
  destruct (R.n_cl s) as [u|]; [destruct (R.atoof u)|];
    destruct (R.n_te s) as [w|]; cbn iota beta; try reflexivity;
    repeat match goal with |- context [if ?c then _ else _] => destruct c; try reflexivity end.
Qed.

(** ** The theorem *)

Lemma ver_gt_10 mi : (P.NGX_HTTP_VERSION_10 <? 1000 + Z.of_nat mi)%Z = (1 <=? mi).
Proof. apply eq_true_iff_eq. unfold P.NGX_HTTP_VERSION_10. rewrite Z.ltb_lt, Nat.leb_le. lia. Qed.

Lemma ver_lt_11 mi : (1000 + Z.of_nat mi <? P.NGX_HTTP_VERSION_11)%Z = negb (1 <=? mi).
Proof.
  apply eq_true_iff_eq. unfold P.NGX_HTTP_VERSION_11. rewrite negb_true_iff, Z.ltb_lt, Nat.leb_gt. lia.
Qed.

Theorem prh_bridge m mi s sl vs ka ka_n :
  (sl <> 0%Z \/ vs = true) ->
  let x := P.mkPrhIn sl vs (match R.n_host s with Some _ => true | None => false end)
             (1000 + Z.of_nat mi)%Z (option_map cbs (R.n_cl s)) (-1)%Z
             (option_map cbs (R.n_te s)) 0%Z (Z.of_nat (R.n_ctype s)) ka ka_n (mval m) 0%Z in
  let o := P.spec_process_request_header x in
  match fv_prh m (1, mi) s with
  | None => P.out_ret o = P.NGX_ERROR
  | Some f =>
      P.out_ret o = P.NGX_OK /\
      P.out_chunked o = (match f with PChunked => 1 | _ => 0 end)%Z /\
      P.out_content_length_n o = (match f with PLength n => Z.of_N n | _ => -1 end)%Z
  end.
Proof.
  intros Hsv. cbv zeta.
  assert (E0 : ((sl =? 0)%Z && negb vs) = false).
  { destruct Hsv as [H | ->]; [rewrite (proj2 (Z.eqb_neq _ _) H)|rewrite andb_false_r]; reflexivity. }
  unfold P.spec_process_request_header, fv_prh. cbn [P.in_server_len P.in_vs_ok P.in_has_host
    P.in_http_version P.in_content_length P.in_content_length_n P.in_transfer_encoding P.in_chunked
    P.in_connection_type P.in_keep_alive P.in_keep_alive_n P.in_method P.in_allow_connect].
  rewrite E0, ver_gt_10, ver_lt_11, mval_connect, mval_trace.
  unfold R.ver11. cbn [fst snd]. rewrite (Nat.leb_refl 1). cbn [andb].
  replace (1000 + Z.of_nat mi =? P.NGX_HTTP_VERSION_11)%Z with (mi =? 1)
    by (apply eq_true_iff_eq; unfold P.NGX_HTTP_VERSION_11; rewrite Z.eqb_eq, Nat.eqb_eq; lia).
  change (0 =? 0)%Z with true. rewrite !orb_true_r.
  destruct (R.n_host s); destruct (1 <=? mi); cbn [negb andb];
    try (split; reflexivity); try reflexivity.
  all: destruct (R.n_cl s) as [u|]; cbn [option_map];
    [rewrite spec_atoof_eq; destruct (R.atoof u) as [n|]; cbn [negb]|].
  all: try (destruct (Z.of_N n =? P.NGX_ERROR)%Z eqn:En;
            [unfold P.NGX_ERROR in En; apply Z.eqb_eq in En; lia|]).
  all: cbn [negb]; try reflexivity.
  all: destruct (R.n_te s) as [w|]; cbn [option_map negb andb]; try reflexivity.
  all: try (rewrite is_chunked_eq; destruct (R.ieq w (R.s2b "chunked")); cbn [negb]; try reflexivity).
  all: destruct (bytes_eqb m (R.s2b "CONNECT")); destruct (bytes_eqb m (R.s2b "TRACE"));
    cbn [orb negb]; try reflexivity; repeat split.
Qed.

Print Assumptions prh_bridge.
Print Assumptions ngx_req_prh.
