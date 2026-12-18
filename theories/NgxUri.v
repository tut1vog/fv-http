(** * nginx 1.31.10: URI normalization and the target it forwards

    [Pair.ngx_fwd] forwards the target nginx received.  That is what
    [ngx_http_proxy_create_request] does for [proxy_pass] without a URI
    part: it copies [r->unparsed_uri] (src/http/modules/ngx_http_proxy_module.c,
    the [unparsed_uri] branch; [r->valid_unparsed_uri] is set unless the
    absolute-form target had an empty path, src/http/ngx_http_request.c
    [ngx_http_process_request_uri]).  But nginx itself routes the request
    (location matching, [try_files], the cache key's [$uri]) on the
    *normalized* path [r->uri], produced by [ngx_http_parse_complex_uri]
    (src/http/ngx_http_parse.c), and with [proxy_pass] carrying a URI part
    it forwards a target built from [r->uri]:
    [uri part] ++ [r->uri] without the location prefix, escaped with
    [ngx_escape_uri(NGX_ESCAPE_URI)] when the original had a %-escape
    ([r->quoted_uri]), ++ "?" ++ args.

    This file models both:
    - [ngx_norm]: [ngx_http_parse_complex_uri] with [merge_slashes on]
      (the default), on an origin-form target.  The state machine is
      transcribed: [sw_usual], [sw_slash], [sw_dot], [sw_dot_dot],
      [sw_quoted], [sw_quoted_second]; a decoded byte is processed again
      in the state the escape started in, except "%", "#" (decoded, then
      kept literally) and "?" (kept literally); "%00" and a ".." above the
      root fail ([NGX_HTTP_PARSE_INVALID_REQUEST]).  The [usual] bitmap
      is [ngx_usual].
    - [ngx_escape_uri]: the [NGX_ESCAPE_URI] table, "%" and two uppercase
      hex digits.
    - [ngx_proxy_target]: the target [ngx_http_proxy_create_request]
      writes, for [proxy_pass] without and with a URI part.

    Results:
    - [ngx_target_verbatim]: without a URI part the back end gets the
      received target, byte for byte: the pair theorems of [Pair] are about
      that target, so they hold unchanged; what differs is the path nginx
      routes on, which is [ngx_norm]'s.  This holds for an origin-form
      target: [r->unparsed_uri] starts at [r->uri_start], which for an
      absolute-form target is its path, so nginx forwards only the path
      (bridge/theories/ImplTarget.v, [c_req_abs_target], from the C code).
    - [ngx_escape_safe]: an escaped path has no SP, no CTL, no "#", "?"
      or "%" except as the start of an escape: it cannot split the request
      line or start a query or fragment.
    - [ngx_norm_plain]: without "%", every byte of the normalized path was
      in the received one (normalization only removes bytes).
    - [pair_ngx_uri_*]: the pair theorems for [proxy_pass] with a URI
      part, where the forwarded target is [ngx_proxy_target].
    - witnesses where nginx's path and the forwarded or RFC path differ:
      [ngx_uri_dot_segments] (nginx routes "/static/../admin" as
      "/admin" and forwards the raw target), [ngx_uri_encoded_slash]
      ("%2F" is a path separator for nginx, not for RFC 3986),
      [ngx_uri_rewrite_decodes] (with a URI part, "%2e%2e" reaches the
      back end as a real ".." removed by nginx: the path the back end gets
      is the one nginx routed on). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec H1Ser FwdSer ReqFwd.
From FvHttp Require Pair NgxReq PingoraFwd.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.

(** ** The [usual] bitmap *)

(** Not usual: 0x00-0x20, "#", "%", "+", ".", "/", "?", 0x7F.  Everything
    from 0x80 is usual (non-Windows build). *)
Definition ngx_usual (b : byte) : bool :=
  let n := bnat b in
  negb ((n <=? 32) || (n =? 35) || (n =? 37) || (n =? 43) || (n =? 46) || (n =? 47) ||
        (n =? 63) || (n =? 127)).

Definition b_slash : byte := x2f.
Definition b_dot : byte := x2e.
Definition b_pct : byte := x25.
Definition b_q : byte := x3f.
Definition b_hash : byte := x23.

Inductive nst := NUsual | NSlash | NDot | NDotDot.

(** The output buffer [u] is kept reversed. *)
Inductive nres := NOk (uri : bytes) (args : option bytes) | NBad.

(** [u -= 4] and back to the previous "/": keep up to that "/". *)
Fixpoint back_to_slash (ru : bytes) : option bytes :=
  match ru with
  | [] => None
  | c :: ru' => if byte_eqb c b_slash then Some ru else back_to_slash ru'
  end.

Definition dotdot_cut (ru : bytes) : option bytes :=
  match ru with
  | _ :: _ :: _ :: ru' => back_to_slash ru'   (* drop "/.." *)
  | _ => None
  end.

Definition hexv (b : byte) : option nat :=
  let n := bnat b in
  if (48 <=? n) && (n <=? 57) then Some (n - 48)
  else let c := Nat.lor n 32 in
       if (97 <=? c) && (c <=? 102) then Some (c - 87) else None.

(** The args after "?": up to the first "#". *)
Fixpoint until_hash (x : bytes) : bytes :=
  match x with [] => [] | b :: x' => if byte_eqb b b_hash then [] else b :: until_hash x' end.

(** One byte [ch] in state [st] with output [ru]; [decoded] marks a byte
    that comes from an escape (processed again, never re-escaped).
    Returns the new state and output, or the end of the path. *)
Inductive step_res := SNext (st : nst) (ru : bytes) | SArgs (ru : bytes) | SDone (ru : bytes) | SBad
  | SPct (st : nst) (ru : bytes).

Definition nstep (st : nst) (ru : bytes) (ch : byte) : step_res :=
  if ngx_usual ch then
    match st with
    | NUsual => SNext NUsual (ch :: ru)
    | _ => SNext NUsual (ch :: ru)
    end
  else
  match st with
  | NUsual =>
      if byte_eqb ch b_slash then SNext NSlash (ch :: ru)
      else if byte_eqb ch b_pct then SPct NUsual ru
      else if byte_eqb ch b_q then SArgs ru
      else if byte_eqb ch b_hash then SDone ru
      else SNext NUsual (ch :: ru)
  | NSlash =>
      if byte_eqb ch b_slash then SNext NSlash ru            (* merge_slashes *)
      else if byte_eqb ch b_dot then SNext NDot (ch :: ru)
      else if byte_eqb ch b_pct then SPct NSlash ru
      else if byte_eqb ch b_q then SArgs ru
      else if byte_eqb ch b_hash then SDone ru
      else SNext NUsual (ch :: ru)
  | NDot =>
      if byte_eqb ch b_slash then SNext NSlash (tl ru)       (* u-- *)
      else if byte_eqb ch b_dot then SNext NDotDot (ch :: ru)
      else if byte_eqb ch b_pct then SPct NDot ru
      else if byte_eqb ch b_q then SArgs (tl ru)
      else if byte_eqb ch b_hash then SDone (tl ru)
      else SNext NUsual (ch :: ru)
  | NDotDot =>
      if byte_eqb ch b_slash || byte_eqb ch b_q || byte_eqb ch b_hash then
        match dotdot_cut ru with
        | None => SBad
        | Some ru' =>
            if byte_eqb ch b_q then SArgs ru'
            else if byte_eqb ch b_hash then SDone ru'
            else SNext NSlash ru'
        end
      else if byte_eqb ch b_pct then SPct NDotDot ru
      else SNext NUsual (ch :: ru)
  end.

(** The end of the input: [sw_dot] drops the ".", [sw_dot_dot] cuts. *)
Definition nfinish (st : nst) (ru : bytes) : option bytes :=
  match st with
  | NDot => Some (tl ru)
  | NDotDot => dotdot_cut ru
  | _ => Some ru
  end.

Fixpoint nrun (fuel : nat) (st : nst) (ru : bytes) (x : bytes) : nres :=
  match fuel with
  | 0 => NBad
  | S f =>
      match x with
      | [] => match nfinish st ru with Some r => NOk (rev r) None | None => NBad end
      | ch :: x' =>
          match nstep st ru ch with
          | SNext st' ru' => nrun f st' ru' x'
          | SArgs ru' => NOk (rev ru') (Some (until_hash x'))
          | SDone ru' => NOk (rev ru') None
          | SBad => NBad
          | SPct qs ru' =>
              (* [sw_quoted], [sw_quoted_second] *)
              match x' with
              | h1 :: h2 :: x'' =>
                  match hexv h1, hexv h2 with
                  | Some a, Some b =>
                      let d := match Byte.of_nat (a * 16 + b) with Some d => d | None => x00 end in
                      if byte_eqb d b_pct || byte_eqb d b_hash || byte_eqb d b_q then
                        nrun f NUsual (d :: ru') x''
                      else if byte_eqb d x00 then NBad
                      else nrun f qs ru' (d :: x'')
                  | _, _ => NBad
                  end
              | _ => NBad
              end
          end
      end
  end.

(** [r->uri] and the args, for an origin-form target. *)
Definition ngx_norm (t : bytes) : nres := nrun (2 * length t + 2) NUsual [] t.

(** ** [ngx_escape_uri] with [NGX_ESCAPE_URI] *)

Definition esc_uri (b : byte) : bool :=
  let n := bnat b in
  (n <=? 32) || (n =? 34) || (n =? 35) || (n =? 37) || (n =? 60) || (n =? 62) || (n =? 63) ||
  (n =? 92) || (n =? 94) || (n =? 96) || (n =? 123) || (n =? 124) || (n =? 125) || (127 <=? n).

Definition hexU1 (k : nat) : byte := PingoraFwd.hexdU k.

Definition esc1 (b : byte) : bytes :=
  if esc_uri b then [b_pct; hexU1 (bnat b / 16); hexU1 (bnat b mod 16)] else [b].

Definition ngx_escape_uri (u : bytes) : bytes := flat_map esc1 u.

(** ** The forwarded target *)

(** [None]: [proxy_pass] without a URI part.  [Some (loc, up)]: in a
    prefix location [loc], [proxy_pass http://backend<up>]. *)
Definition proxy_cfg := option (bytes * bytes).

Definition has_pct (t : bytes) : bool := existsb (byte_eqb b_pct) t.

Definition ngx_proxy_target (cfg : proxy_cfg) (t : bytes) : option bytes :=
  match cfg with
  | None => Some t
  | Some (loc, up) =>
      match ngx_norm t with
      | NBad => None
      | NOk uri args =>
          let rest := skipn (Nat.min (length loc) (length uri)) uri in
          let rest' := if has_pct t then ngx_escape_uri rest else rest in
          Some (up ++ rest' ++ match args with Some a => if is_nil a then [] else x3f :: a | None => [] end)
      end
  end.

Theorem ngx_target_verbatim t : ngx_proxy_target None t = Some t.
Proof. reflexivity. Qed.

(** ** Escaped bytes are safe on a request line *)

Lemma bnat_lt b : bnat b < 256.
Proof. unfold bnat. pose proof (Byte.to_nat_bounded b). lia. Qed.

Definition safe_b (b : byte) : bool :=
  negb (esc_uri b) || byte_eqb b b_pct.

Lemma hexU1_safe k : k < 16 -> safe_b (hexU1 k) = true.
Proof. intros H. do 16 (destruct k as [|k]; [reflexivity|]). lia. Qed.

Theorem ngx_escape_safe u : Forall (fun b => safe_b b = true) (ngx_escape_uri u).
Proof.
  induction u as [|b u IH]; [constructor|]. cbn [ngx_escape_uri flat_map].
  apply Forall_app. split; [|exact IH]. unfold esc1.
  destruct (esc_uri b) eqn:E.
  - constructor; [reflexivity|]. constructor; [apply hexU1_safe; apply Nat.div_lt_upper_bound; pose proof (bnat_lt b); lia|].
    constructor; [apply hexU1_safe; apply Nat.mod_upper_bound; lia|constructor].
  - constructor; [unfold safe_b; rewrite E; reflexivity|constructor].
Qed.

Lemma safe_not_sp_ctl b : safe_b b = true -> 32 < bnat b /\ bnat b < 127.
Proof. destruct b; vm_compute; intros H; first [discriminate H | cbn; lia]. Qed.

(** ** Without "%", normalization only removes bytes *)

Lemma back_to_slash_sub ru r : back_to_slash ru = Some r -> forall b, In b r -> In b ru.
Proof.
  induction ru as [|c ru IH]; cbn; intros H; [discriminate|].
  destruct (byte_eqb c b_slash); [injection H as <-; auto|]. intros b Hb. right. exact (IH H b Hb).
Qed.

Lemma dotdot_sub ru r : dotdot_cut ru = Some r -> forall b, In b r -> In b ru.
Proof.
  destruct ru as [|a [|b' [|c ru]]]; cbn; intros H; try discriminate.
  intros b Hb. right; right; right. exact (back_to_slash_sub _ _ H b Hb).
Qed.

Lemma tl_sub (ru : bytes) b : In b (tl ru) -> In b ru.
Proof. destruct ru; cbn; auto. Qed.

Lemma until_hash_sub x b : In b (until_hash x) -> In b x.
Proof.
  induction x as [|c x IH]; cbn; [auto|]. destruct (byte_eqb c b_hash); cbn; [tauto|].
  intros [->|H]; auto.
Qed.

Definition Sub (src ru : bytes) : Prop := forall b, In b ru -> In b src.

Lemma nstep_sub src st ru ch :
  Sub src ru -> In ch src ->
  match nstep st ru ch with
  | SNext _ r | SArgs r | SDone r | SPct _ r => Sub src r
  | SBad => True
  end.
Proof.
  intros Hs Hc. unfold nstep, Sub in *.
  assert (Hcons : forall b, In b (ch :: ru) -> In b src) by (intros b [<-|Hb]; auto).
  assert (Htl : forall b, In b (tl ru) -> In b src) by (intros b Hb; apply Hs; apply tl_sub; exact Hb).
  destruct (ngx_usual ch); [destruct st; exact Hcons|].
  destruct st;
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; auto;
  try (destruct (dotdot_cut ru) as [r|] eqn:Ed; [|exact I];
       repeat match goal with |- context [if ?c then _ else _] => destruct c end;
       intros b Hb; apply Hs; exact (dotdot_sub _ _ Ed b Hb)).
Qed.

Theorem ngx_norm_plain t uri args :
  has_pct t = false -> ngx_norm t = NOk uri args ->
  (forall b, In b uri -> In b t) /\ (forall a, args = Some a -> forall b, In b a -> In b t).
Proof.
  unfold ngx_norm. generalize (2 * length t + 2) as fuel. intros fuel Hp.
  assert (Hsub : forall x, (forall b, In b x -> In b t) -> has_pct x = false ->
            forall f st ru, Sub t ru -> nrun f st ru x = NOk uri args ->
            (forall b, In b uri -> In b t) /\ (forall a, args = Some a -> forall b, In b a -> In b t)).
  { induction x as [|ch x IH]; intros Hx Hpx f st ru Hru H; destruct f as [|f]; try discriminate; cbn [nrun] in H.
    - destruct (nfinish st ru) as [r|] eqn:Ef; [|discriminate]. injection H as <- <-.
      split; [|discriminate]. intros b Hb. apply in_rev in Hb. apply Hru.
      destruct st; cbn in Ef; injection Ef as <- || (apply (dotdot_sub _ _ Ef b Hb)); auto.
      all: try (apply tl_sub; exact Hb).
    - cbn [has_pct existsb] in Hpx. apply orb_false_iff in Hpx as [Hc Hpx].
      pose proof (nstep_sub t st ru ch Hru (Hx ch (or_introl eq_refl))) as Hn.
      destruct (nstep st ru ch) as [st' r|r|r| |qs r] eqn:Es.
      + exact (IH (fun b Hb => Hx b (or_intror Hb)) Hpx f st' r Hn H).
      + injection H as <- <-. split.
        * intros b Hb. apply in_rev in Hb. exact (Hn b Hb).
        * intros a [= <-] b Hb. apply Hx. right. exact (until_hash_sub _ _ Hb).
      + injection H as <- <-. split; [|discriminate]. intros b Hb. apply in_rev in Hb. exact (Hn b Hb).
      + discriminate.
      + exfalso. unfold nstep in Es.
        destruct (ngx_usual ch); [destruct st; discriminate|].
        assert (Hnp : byte_eqb ch b_pct = false).
        { destruct (byte_eqb ch b_pct) eqn:E1; [|reflexivity]. apply byte_eqb_eq in E1. subst ch.
          rewrite (proj2 (byte_eqb_eq b_pct b_pct) eq_refl) in Hc. discriminate. }
        destruct st; rewrite ?Hnp in Es;
        repeat match type of Es with context [if ?c then _ else _] => destruct c end; try discriminate;
        destruct (dotdot_cut ru); try discriminate;
        repeat match type of Es with context [if ?c then _ else _] => destruct c end; discriminate. }
  intros H. exact (Hsub t (fun b Hb => Hb) Hp fuel NUsual [] (fun b Hb => match Hb with end) H).
Qed.

(** ** Pair theorems for [proxy_pass] with a URI part *)

Definition ngx_uri_front (w : qwrite) : Prop :=
  exists cfg hostv buffering part m t t' fs chunked body,
    ngx_proxy_target cfg t = Some t' /\
    w = Pair.ngx_fwd hostv buffering part m t' fs chunked body /\
    Pair.ngx_fwd_ok hostv m t' fs = true /\
    (chunked && negb buffering = true -> concat (part body) = body).

Lemma ngx_uri_front_ngx w : ngx_uri_front w -> Pair.ngx_front w.
Proof.
  intros (cfg & hostv & buffering & part & m & t & t' & fs & chunked & body & _ & -> & Hok & Hp).
  exists hostv, buffering, part, m, t', fs, chunked, body. auto.
Qed.

Ltac pair_tac F := intros H; apply be_stream_prefix; [apply F|];
  eapply Forall_impl; [|exact H]; intros w Hw; exact (Pair.ngx_front_ok w (ngx_uri_front_ngx w Hw)).

Theorem pair_ngx_uri_hap fuel ws : Forall ngx_uri_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac faithful_hap. Qed.

Theorem pair_ngx_uri_ngx lim fuel ws : Forall ngx_uri_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac faithful_ngx. Qed.

Theorem pair_ngx_uri_rfc q fuel ws : Forall ngx_uri_front ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac faithful_spec. Qed.

Theorem pair_ngx_uri_pg fuel ws : Forall ngx_uri_front ws ->
  exists k, k <= length ws /\ be_stream PingoraFwd.be_pg fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac PingoraFwd.faithful_pg. Qed.

Theorem pair_ngx_uri_node fuel ws : Forall ngx_uri_front ws ->
  exists k, k <= length ws /\ be_stream PingoraFwd.be_node fuel (qstream ws) = map qw_view (firstn k ws).
Proof. pair_tac PingoraFwd.faithful_node. Qed.

(** ** What normalization does, computed *)

Example ngx_norm_examples :
  ngx_norm (s2b "/a/b") = NOk (s2b "/a/b") None /\
  ngx_norm (s2b "/a//b/./c") = NOk (s2b "/a/b/c") None /\
  ngx_norm (s2b "/a/b/../c?x=1#f") = NOk (s2b "/a/c") (Some (s2b "x=1")) /\
  ngx_norm (s2b "/a/..") = NOk (s2b "/") None /\
  ngx_norm (s2b "/..") = NBad /\
  ngx_norm (s2b "/a/%2e%2E/b") = NOk (s2b "/b") None /\
  ngx_norm (s2b "/a%3Fb") = NOk (s2b "/a?b") None /\
  ngx_norm (s2b "/a%00") = NBad /\
  ngx_norm (s2b "/a%2") = NBad.
Proof. vm_compute. repeat split. Qed.

(** ** Where nginx's path and the forwarded path differ *)

(** Dot segments, default [proxy_pass]: nginx matches its locations
    against "/admin"; the back end gets "/static/../admin".  A back end
    that does not remove dot segments serves a different resource from
    the one nginx's location rules were written for. *)
Theorem ngx_uri_dot_segments :
  ngx_norm (s2b "/static/../admin") = NOk (s2b "/admin") None /\
  ngx_proxy_target None (s2b "/static/../admin") = Some (s2b "/static/../admin").
Proof. vm_compute. split; reflexivity. Qed.

(** An encoded slash: nginx decodes "%2F" and then treats it as a path
    separator, so "/a%2F..%2Fadmin" is "/admin" to nginx.  In RFC 3986
    "%2F" is data inside one segment, so dot-segment removal leaves the
    path alone: a back end that follows the RFC sees one segment
    "a%2F..%2Fadmin", nginx routed "/admin". *)
Theorem ngx_uri_encoded_slash :
  ngx_norm (s2b "/a%2F..%2Fadmin") = NOk (s2b "/admin") None /\
  ngx_proxy_target None (s2b "/a%2F..%2Fadmin") = Some (s2b "/a%2F..%2Fadmin").
Proof. vm_compute. split; reflexivity. Qed.

(** With a URI part the back end gets what nginx routed on: in
    [location /static/] with [proxy_pass http://b/files/], "%2e%2e" is a
    real "..", nginx removes it, and the target is built from the result
    (escaped again, since the original was quoted). *)
Theorem ngx_uri_rewrite_decodes :
  ngx_proxy_target (Some (s2b "/static/", s2b "/files/")) (s2b "/static/%2e%2e/static/a%20b?q")
    = Some (s2b "/files/a%20b?q") /\
  ngx_proxy_target (Some (s2b "/static/", s2b "/files/")) (s2b "/static/x/../y")
    = Some (s2b "/files/y").
Proof. vm_compute. split; reflexivity. Qed.
