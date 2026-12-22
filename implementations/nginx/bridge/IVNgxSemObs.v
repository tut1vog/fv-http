(** * IV73-IV77: what nginx makes of a request, as values of its own

    The results are nginx's: where it refused, with the code it had, or
    what it accepted, with the bytes and the raw decisions.  They are not
    a common language for HTTP implementations, and no profile is
    mentioned; a theory of requests reads from them what it needs.

    - [lobs] (IV74): the request line: method (code and bytes), version,
      the request target's bytes and [r->unparsed_uri];
    - [obs] (IV74-IV76): an accepted request: the line, the header lines
      as they were handed to the handlers, the first value of the fields
      that later stages read, [connection_type]; the body decision, raw
      ([content_length_n], [chunked]) and named ([bdec]); whether the
      connection is closed after it by [ngx_http_handler]'s decision;
    - [result] (IV73): how the bytes of one request ended, with a
      constructor for every place where the stages stop;
    - [obs_state] (IV77): the observation of a run is the final state's,
      and each part of it is a function of the line and the header lines;
      [accepted_request]: what holds of every accepted request (body
      framing, Host, CONNECT, TRACE);
    - [result_det]: in one configuration the request determines the
      result: the free length of the server name is not observed;
    - [BodyRun], [WRun] (IV75): from bytes: the runs of the three callers
      (request line, header lines, body) on one stream, with any reads,
      with the stages between them.

    No axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Integers.
From NginxFV Require SpecRequestLine SpecRequestLineProps SpecProcessLine SpecHeadersIn SpecPrhHeader SpecPrhCall SpecKeepalive SpecTarget.
From NginxFV Require SpecLineCaller SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun.
Import ListNotations.
Local Open Scope Z_scope.

Module CL := NginxFV.SpecLineCaller.
Module HSC := NginxFV.SpecHeaderCaller.
Module BSC := NginxFV.SpecBodyCaller.

Local Abbreviation pl s := (RL.parse s 0 RL.fresh).

(** ** The request line (IV74) *)

Record lobs : Type := mkLobs {
  lo_code : Z;              (* r->method *)
  lo_method : list Z;       (* its bytes *)
  lo_version : Z;           (* r->http_version: 9, or 1000 and more *)
  lo_target : list Z;       (* the request target, as it stands in the line *)
  lo_uri : list Z }.        (* r->unparsed_uri *)

(** The bytes from [request_start] to [method_end]. *)
Definition method_bytes (s : list Z) (m : RL.st) : list Z :=
  match RL.s_rs m, RL.s_me m with RL.PAt a, RL.PAt e => SpecProcessLine.seg s a (e + 1) | _, _ => [] end.

Definition lobs_of (s : list Z) (m : RL.st) (ver : Z) (t : list Z) : lobs :=
  mkLobs (RL.s_method m) (method_bytes s m) ver t (ST.uri_bytes s m).

(** ** An accepted request (IV74-IV76) *)

(** How the body is read: [ngx_http_read_client_request_body] looks at
    [chunked] first, then at [content_length_n]. *)
Inductive bdec : Type := BdNone | BdLength (n : Z) | BdChunked.
Definition bdec_of (cl ch : Z) : bdec := if ch =? 1 then BdChunked else if cl <? 0 then BdNone else BdLength cl.

Record obs : Type := mkObs {
  ob_line : lobs;
  ob_fields : list S.line;          (* the header lines handed to the handlers *)
  ob_host : option (list Z);        (* the Host line's value *)
  ob_cl : option (list Z);          (* Content-Length's value *)
  ob_te : option (list Z);          (* Transfer-Encoding's value *)
  ob_ctype : Z;                     (* connection_type: 0, 1 close, 2 keep-alive *)
  ob_cl_n : Z;                      (* content_length_n; -1: none *)
  ob_chunked : Z;                   (* chunked *)
  ob_body : bdec;
  ob_closes : bool }.               (* r->keepalive is 0 after ngx_http_handler *)

(** The observation is read from the final state. *)
Definition obs_of (ls : list S.line) (q : Q.req) (t : list Z) (c : bool) : obs :=
  mkObs (lobs_of (Q.rq_line q) (Q.rq_p q) (Q.rq_ver q) t) ls
    (Q.first (Q.rq_hin q) "host"%string) (Q.first (Q.rq_hin q) "content_length"%string) (Q.first (Q.rq_hin q) "transfer_encoding"%string)
    (S.ctype (Q.rq_hin q)) (Q.rq_cl q) (Q.rq_ch q) (bdec_of (Q.rq_cl q) (Q.rq_ch q)) c.

(** ** The results (IV73) *)

Inductive result : Type :=
| RsLine (rc : Z)                      (* the request-line parser: its code *)
| RsHost                               (* the Host check of the request line *)
| RsHeader                             (* the header-line parser: NGX_HTTP_PARSE_INVALID_HEADER *)
| RsHand                               (* a header handler: NGX_ERROR *)
| RsPrh (status : option Z)            (* ngx_http_process_request_header: the status it ended with *)
| RsAcc09 (l : lobs)                   (* an HTTP/0.9 request: no header, no body *)
| RsAcc (r : obs) (body rest : list Z). (* accepted: the body's data; the bytes after the request *)

(** What a run of the stages shows, before the body is read. *)
Definition view (s : list Z) (ls : list S.line) (j : Q.jout) (body rest : list Z) : result :=
  match j with
  | Q.RefHost => RsHost
  | Q.RefHand => RsHand
  | Q.RefPrh o => RsPrh (P.finalized_status (filter SpecPrhCall.is_fin (P.out_events o)))
  | Q.Acc09 t => RsAcc09 (lobs_of s (RL.r_st (pl s)) (match RL.r_version (pl s) with Some v => v | None => 0 end) t)
  | Q.Acc q t _ c => RsAcc (obs_of ls q t c) body rest
  end.

(** ** IV77: the observation and the state *)

(** The header processing's facts about an accepted request. *)
Theorem prh_accepts n vs hh ver cl cln te ch ct ka kan me a :
  let o := P.spec_process_request_header (P.mkPrhIn n vs hh ver cl cln te ch ct ka kan me a) in
  P.out_ret o = P.NGX_OK ->
  (hh = true \/ ver <= 1000) /\
  P.out_content_length_n o = match cl with Some b => P.spec_atoof b | None => cln end /\
  (cl <> None -> P.out_content_length_n o <> -1) /\
  match te with
  | Some b => 1001 <= ver /\ P.is_chunked b = true /\ cl = None /\ P.out_chunked o = 1
  | None => P.out_chunked o = ch
  end /\
  (me = P.NGX_HTTP_CONNECT -> ver = 1001 /\ a <> 0 /\ P.out_content_length_n o <= 0 /\ P.out_chunked o = 0) /\
  me <> P.NGX_HTTP_TRACE.
Proof.
  cbv zeta. unfold P.spec_process_request_header.
  cbn [P.in_server_len P.in_vs_ok P.in_has_host P.in_http_version P.in_content_length P.in_content_length_n P.in_transfer_encoding P.in_chunked
    P.in_connection_type P.in_keep_alive P.in_keep_alive_n P.in_method P.in_allow_connect].
  unfold P.NGX_OK, P.NGX_ERROR, P.NGX_HTTP_VERSION_10, P.NGX_HTTP_VERSION_11.
  set (ev := if n =? 0 then _ else _). clearbody ev.
  destruct ((n =? 0) && negb vs)%bool; [discriminate|].
  destruct (negb hh && (1000 <? ver))%bool eqn:Hh; [discriminate|].
  assert (H1 : hh = true \/ ver <= 1000).
  { destruct hh; [left; reflexivity|right]. cbn in Hh. apply Z.ltb_ge in Hh. exact Hh. }
  set (kv := if ct =? P.NGX_HTTP_CONNECTION_KEEP_ALIVE then _ else _). clearbody kv.
  destruct cl as [b|].
  - destruct (Z.eqb_spec (P.spec_atoof b) (-1)) as [Er|Er]; [discriminate|].
    destruct te as [tb|]; [destruct (ver <? 1001); [discriminate|]; destruct (P.is_chunked tb); discriminate|].
    destruct (Z.eqb_spec me P.NGX_HTTP_CONNECT) as [M|M].
    + destruct (negb (ver =? 1001) || (a =? 0))%bool eqn:E1; [discriminate|].
      destruct ((0 <? P.spec_atoof b) || negb (ch =? 0))%bool eqn:E2; [discriminate|].
      apply orb_false_iff in E1 as [E1 E1']. apply orb_false_iff in E2 as [E2 E2'].
      apply negb_false_iff, Z.eqb_eq in E1. apply Z.eqb_neq in E1'. apply Z.ltb_ge in E2. apply negb_false_iff, Z.eqb_eq in E2'.
      cbn [P.out_ret P.out_content_length_n P.out_chunked]. intros _.
      split; [exact H1|]. split; [reflexivity|]. split; [intros _; exact Er|]. split; [reflexivity|].
      split; [intros _; auto|]. rewrite M. discriminate.
    + destruct (Z.eqb_spec me P.NGX_HTTP_TRACE) as [M'|M']; [discriminate|].
      cbn [P.out_ret P.out_content_length_n P.out_chunked]. intros _.
      split; [exact H1|]. split; [reflexivity|]. split; [intros _; exact Er|]. split; [reflexivity|]. split; [intros X; contradiction|exact M'].
  - destruct te as [tb|].
    + destruct (Z.ltb_spec ver 1001) as [L|L]; [discriminate|]. destruct (P.is_chunked tb) eqn:Ck; [|discriminate].
      destruct (Z.eqb_spec me P.NGX_HTTP_CONNECT) as [M|M].
      * destruct (negb (ver =? 1001) || (a =? 0))%bool; [discriminate|]. rewrite orb_true_r. discriminate.
      * destruct (Z.eqb_spec me P.NGX_HTTP_TRACE) as [M'|M']; [discriminate|].
        cbn [P.out_ret P.out_content_length_n P.out_chunked]. intros _.
        split; [exact H1|]. split; [reflexivity|]. split; [congruence|]. split; [auto|]. split; [intros X; contradiction|exact M'].
    + destruct (Z.eqb_spec me P.NGX_HTTP_CONNECT) as [M|M].
      * destruct (negb (ver =? 1001) || (a =? 0))%bool eqn:E1; [discriminate|].
        destruct ((0 <? cln) || negb (ch =? 0))%bool eqn:E2; [discriminate|].
        apply orb_false_iff in E1 as [E1 E1']. apply orb_false_iff in E2 as [E2 E2'].
        apply negb_false_iff, Z.eqb_eq in E1. apply Z.eqb_neq in E1'. apply Z.ltb_ge in E2. apply negb_false_iff, Z.eqb_eq in E2'.
        cbn [P.out_ret P.out_content_length_n P.out_chunked]. intros _.
        split; [exact H1|]. split; [reflexivity|]. split; [congruence|]. split; [reflexivity|].
        split; [intros _; auto|]. rewrite M. discriminate.
      * destruct (Z.eqb_spec me P.NGX_HTTP_TRACE) as [M'|M']; [discriminate|].
        cbn [P.out_ret P.out_content_length_n P.out_chunked]. intros _.
        split; [exact H1|]. split; [reflexivity|]. split; [congruence|]. split; [reflexivity|]. split; [intros X; contradiction|exact M'].
Qed.

(** The number that [ngx_atoof] reads, and the comparison with
    ["chunked"], of a value's bytes. *)
Definition num (v : list Z) : Z := P.spec_atoof (map Byte.repr v).
Definition is_ck (v : list Z) : bool := P.is_chunked (map Byte.repr v).

(** The same in a state. *)
Lemma rec_accepts q vs a :
  let o := P.spec_process_request_header (rec_of q vs a) in let f := Q.first (Q.rq_hin q) in
  P.out_ret o = P.NGX_OK ->
  (f "host"%string <> None \/ Q.rq_ver q <= 1000) /\
  P.out_content_length_n o = match f "content_length"%string with Some v => num v | None => Q.rq_cl q end /\
  (forall v, f "content_length"%string = Some v -> num v <> -1) /\
  match f "transfer_encoding"%string with
  | Some v => 1001 <= Q.rq_ver q /\ is_ck v = true /\ f "content_length"%string = None /\ P.out_chunked o = 1
  | None => P.out_chunked o = Q.rq_ch q
  end /\
  (Q.rq_method q = P.NGX_HTTP_CONNECT -> Q.rq_ver q = 1001 /\ a <> 0 /\ P.out_content_length_n o <= 0 /\ P.out_chunked o = 0) /\
  Q.rq_method q <> P.NGX_HTTP_TRACE.
Proof.
  cbv zeta. intros Ok. pose proof (prh_accepts _ _ _ _ _ _ _ _ _ _ _ _ _ Ok) as A. cbv zeta in A.
  change (P.mkPrhIn (Q.rq_srv q) vs _ _ _ _ _ _ _ _ _ _ _) with (rec_of q vs a) in A.
  generalize dependent (P.spec_process_request_header (rec_of q vs a)). intros o _ (A1 & A2 & A3 & A4 & A5 & A6). unfold Q.first, num, is_ck.
  split; [destruct (S.slots (Q.rq_hin q) "host"%string); [right; destruct A1 as [A1|A1]; [discriminate A1|exact A1]|left; discriminate]|].
  destruct (S.slots (Q.rq_hin q) "content_length"%string) as [|l r]; cbn [hd_error option_map] in *.
  - split; [exact A2|]. split; [discriminate|]. split; [|split; [exact A5|exact A6]].
    destruct (S.slots (Q.rq_hin q) "transfer_encoding"%string); [exact A4|]. destruct A4 as (B1 & B2 & _ & B4). split; [exact B1|]. split; [exact B2|]. split; [reflexivity|exact B4].
  - split; [exact A2|]. split; [intros v Ev; injection Ev as <-; rewrite <- A2; apply A3; discriminate|]. split; [|split; [exact A5|exact A6]].
    destruct (S.slots (Q.rq_hin q) "transfer_encoding"%string); [exact A4|]. destruct A4 as (_ & _ & B & _). discriminate B.
Qed.

Section Obs.
  Variable on : S.guard -> bool.
  Variable C : Q.conf.
  Variable Srv : Q.srvR.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.
  Hypothesis CS : Calls on V Call Disp PCall TgtR KR.

  Local Abbreviation JRun := (Q.JRun C Srv V Call Disp PCall TgtR KR).

  (** Every part of the observation of an accepted request, from the
      final state on the left, is a function of the line and the header
      lines on the right. *)
  Theorem obs_state s ls q t o c : JRun s ls (Q.Acc q t o c) ->
    let r := obs_of ls q t c in let m := RL.r_st (pl s) in
    exists ver h, RL.r_rc (pl s) = RL.NGX_OK /\ RL.r_version (pl s) = Some ver /\ 1000 <= ver < 2000 /\ host_okb s m = true /\
      lines_fun on ls S.hst0 = Some h /\ Q.rq_hin q = h /\
      ob_line r = mkLobs (RL.s_method m) (method_bytes s m) ver (ST.target_history s) (ST.uri_bytes s m) /\
      ST.TargetP s (lo_target (ob_line r)) /\
      ob_fields r = ls /\ ob_host r = Q.first h "host"%string /\ ob_cl r = Q.first h "content_length"%string /\
      ob_te r = Q.first h "transfer_encoding"%string /\ ob_ctype r = S.ctype h /\
      ob_cl_n r = match ob_cl r with Some v => num v | None => -1 end /\
      ob_chunked r = match ob_te r with Some _ => 1 | None => 0 end /\
      ob_closes r = (K.handler_keepalive (K.mkKaIn (RL.s_method m) (S.ctype h) ver 0) =? 0).
  Proof.
    intros J. cbv zeta. pose proof J as J1. destruct (run_is_fun _ _ _ _ _ _ _ _ _ CS _ _ _ J) as (vs & a & n & E & _). unfold sem_fun in E.
    destruct (RL.r_version (pl s)) as [ver|] eqn:Vr; [|discriminate]. destruct (Z.eqb_spec (RL.r_rc (pl s)) RL.NGX_OK) as [Rc|]; [|discriminate].
    destruct (host_okb s (RL.r_st (pl s))) eqn:Ho; [|discriminate]. cbn [negb] in E.
    destruct (Z.ltb_spec ver 1000) as [W|W]; [discriminate|]. destruct (lines_fun on ls S.hst0) as [h|] eqn:Lf; [|discriminate].
    cbv zeta in E. set (x := rec_of _ vs a) in E.
    destruct (Z.eqb_spec (P.out_ret (P.spec_process_request_header x)) P.NGX_OK) as [Ok|]; [|discriminate].
    injection E as Eq Et Eo Ec. exists ver, h.
    destruct (rec_accepts _ _ _ Ok) as (_ & A2 & _ & A4 & _). fold x in A2, A4.
    split; [exact Rc|]. split; [reflexivity|]. split; [split; [exact W|exact (proj2 (version_range s ver Vr))]|]. split; [reflexivity|]. split; [reflexivity|].
    subst q. split; [reflexivity|]. subst t. split; [reflexivity|].
    split.
    { inversion J1 as [| | | |q0 q1 q2 q3 o' q4 t' k F L W' H T Pr O Tg Kr]; subst. cbn [obs_of ob_line lobs_of lo_target].
      pose proof (cs_target _ _ _ _ _ _ _ CS _ _ Tg) as X. exact X. }
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact A2|]. split; [|rewrite <- Ec; reflexivity].
    change (P.out_chunked (P.spec_process_request_header x) = match Q.first h "transfer_encoding"%string with Some _ => 1 | None => 0 end).
    change (Q.rq_hin (at_prh s (RL.r_st (pl s)) ver n h)) with h in A4.
    destruct (Q.first h "transfer_encoding"%string); [exact (proj2 (proj2 (proj2 A4)))|exact A4].
  Qed.

  (** What holds of every accepted request, in the terms of the
      observation: Host is there from HTTP/1.1 on; the body has one
      framing; Transfer-Encoding is ["chunked"], in HTTP/1.1, and alone;
      a CONNECT is HTTP/1.1, needs [allow_connect] and has no body; no
      TRACE. *)
  Theorem accepted_request s ls q t o c : JRun s ls (Q.Acc q t o c) ->
    let r := obs_of ls q t c in let ver := lo_version (ob_line r) in
    (ob_host r <> None \/ ver <= 1000) /\
    match ob_te r with
    | Some v => 1001 <= ver /\ is_ck v = true /\ ob_cl r = None /\ ob_body r = BdChunked
    | None => ob_body r = match ob_cl r with Some v => bdec_of (num v) 0 | None => BdNone end
    end /\
    (forall v, ob_cl r = Some v -> num v <> -1) /\
    (lo_code (ob_line r) = P.NGX_HTTP_CONNECT -> ver = 1001 /\ ob_te r = None /\ ob_cl_n r <= 0 /\ exists a, Q.cf_connect C a /\ a <> 0) /\
    lo_code (ob_line r) <> P.NGX_HTTP_TRACE.
  Proof.
    intros J. cbv zeta. destruct (run_is_fun _ _ _ _ _ _ _ _ _ CS _ _ _ J) as (vs & a & n & E & A). unfold sem_fun in E.
    destruct (RL.r_version (pl s)) as [ver|] eqn:Vr; [|discriminate]. destruct (RL.r_rc (pl s) =? RL.NGX_OK); [|discriminate].
    destruct (negb (host_okb s (RL.r_st (pl s)))); [discriminate|].
    destruct (ver <? 1000); [discriminate|]. destruct (lines_fun on ls S.hst0) as [h|] eqn:Lf; [|discriminate].
    cbv zeta in E. set (x := rec_of _ vs a) in E.
    destruct (Z.eqb_spec (P.out_ret (P.spec_process_request_header x)) P.NGX_OK) as [Ok|]; [|discriminate].
    injection E as Eq Et Eo Ec. cbn [Asked] in A. destruct A as [_ A].
    destruct (rec_accepts _ _ _ Ok) as (A1 & A2 & A3 & A4 & A5 & A6). fold x in A2, A4, A5.
    set (q0 := at_prh s (RL.r_st (pl s)) ver n h) in *.
    assert (R : ob_host (obs_of ls q t c) = Q.first (Q.rq_hin q0) "host"%string /\ lo_version (ob_line (obs_of ls q t c)) = Q.rq_ver q0 /\
      ob_te (obs_of ls q t c) = Q.first (Q.rq_hin q0) "transfer_encoding"%string /\ ob_cl (obs_of ls q t c) = Q.first (Q.rq_hin q0) "content_length"%string /\
      ob_body (obs_of ls q t c) = bdec_of (P.out_content_length_n (P.spec_process_request_header x)) (P.out_chunked (P.spec_process_request_header x)) /\
      lo_code (ob_line (obs_of ls q t c)) = Q.rq_method q0 /\ ob_cl_n (obs_of ls q t c) = P.out_content_length_n (P.spec_process_request_header x))
      by (subst q; repeat split; reflexivity).
    destruct R as (-> & -> & -> & -> & -> & -> & ->). change (Q.rq_cl q0) with (-1) in *. change (Q.rq_ch q0) with 0 in *.
    split; [exact A1|]. split.
    { destruct (Q.first (Q.rq_hin q0) "transfer_encoding"%string) as [v|].
      - destruct A4 as (B1 & B2 & B3 & B4). rewrite B4. auto.
      - rewrite A4, A2. destruct (Q.first (Q.rq_hin q0) "content_length"%string); reflexivity. }
    split; [exact A3|]. split; [|exact A6]. intros M. destruct (A5 M) as (B1 & B2 & B3 & B4). split; [exact B1|].
    split; [|split; [exact B3|exists a; split; [exact (A M)|exact B2]]].
    destruct (Q.first (Q.rq_hin q0) "transfer_encoding"%string); [|reflexivity]. destruct A4 as (_ & _ & _ & A4). congruence.
  Qed.

  (** IV-F15: the observation does not show the server name's length, so
      in one configuration the request determines the result. *)
  Lemma view_blur s ls j body rest : view s ls (blur j) body rest = view s ls j body rest.
  Proof.
    destruct j as [| |o|t|q t o c]; try reflexivity. cbn [blur view erase P.out_events]. do 2 f_equal.
    induction (P.out_events o) as [|e l IH]; [reflexivity|]. cbn [filter]. destruct (SpecPrhCall.is_fin e) eqn:E; [cbn [filter]; rewrite E, IH; reflexivity|exact IH].
  Qed.

  Theorem result_det s ls j j' body rest :
    (forall b, Q.cf_lookup C b -> b = true) -> (forall a a', Q.cf_connect C a -> Q.cf_connect C a' -> a = a') ->
    JRun s ls j -> JRun s ls j' -> view s ls j body rest = view s ls j' body rest.
  Proof.
    intros CL CC J J'. rewrite <- (view_blur s ls j), <- (view_blur s ls j').
    now rewrite (run_det on C Srv V Call Disp PCall TgtR KR s ls j j' CS CL CC J J').
  Qed.

  (** ** From bytes (IV75) *)

  (** The header caller's start: the request-line caller's last buffer,
      at the position where the line ended. *)
  Definition head_start (c1 : CL.cfg) (k1 : Z) : HSC.hcfg := HSC.HC (CL.cbuf c1) 0 k1 k1 SpecHeader.fresh 0 [].
  (** The client's bytes: what was read, in order, then [z]. *)
  Definition stream (c1 : CL.cfg) (c2 : HSC.hcfg) (r3 z : list Z) : list Z :=
    firstn (Z.to_nat (CL.c_d c1)) (CL.c_w c1) ++ firstn (Z.to_nat (HSC.h_d c2)) (HSC.h_w c2) ++ r3 ++ z.

  (** The body caller, by the raw decision [cl], [ch], started on the
      buffer [w] at [b->pos = p], read the stream [r] and took [out]; the
      body ends at [e] of [r]. *)
  Inductive BodyRun (cl ch : Z) (w : list Z) (p : Z) : list Z -> list Z -> Z -> Prop :=
  | BRNone : ch <> 1 -> cl < 0 -> BodyRun cl ch w p w [] p
  | BRLength c : ch <> 1 -> 0 <= cl -> BSC.LStarB (BSC.LC w 0 p cl []) c -> BSC.l_rest c = 0 ->
      BodyRun cl ch w p (BSC.l_w c) (BSC.l_out c) (BSC.l_d c + BSC.l_p c)
  | BRChunked c kb sz1 : ch = 1 -> SpecChunked.bytes_ok w ->
      BSC.KStar (BSC.KC w 0 p SpecChunked.CStart 0 []) c -> BSC.kcall c = SpecChunked.ODone kb sz1 ->
      BodyRun cl ch w p (BSC.k_w c) (BSC.k_out c) (BSC.k_d c + kb + 1).

  (** The three runs follow the named decision. *)
  Theorem body_by_dec cl ch w p r out e : BodyRun cl ch w p r out e ->
    match bdec_of cl ch with
    | BdNone => r = w /\ out = [] /\ e = p
    | BdLength n => n = cl /\ exists c, BSC.LStarB (BSC.LC w 0 p n []) c /\ BSC.l_rest c = 0 /\ out = BSC.l_out c
    | BdChunked => exists c, BSC.KStar (BSC.KC w 0 p SpecChunked.CStart 0 []) c /\ out = BSC.k_out c
    end.
  Proof.
    intros [C1 L|c C1 L S1 Z0|c kb sz1 C1 _ S1 _]; unfold bdec_of.
    - rewrite (proj2 (Z.eqb_neq _ _) C1), (proj2 (Z.ltb_lt _ _) L). auto.
    - rewrite (proj2 (Z.eqb_neq _ _) C1), (proj2 (Z.ltb_ge _ _) L). split; [reflexivity|]. exists c. auto.
    - subst ch. exists c. auto.
  Qed.

  Definition line_call (c : CL.cfg) : RL.result := RL.parse (CL.cbuf c) (CL.c_pos c) (CL.c_m c).
  Definition line_init (w : list Z) : CL.cfg := CL.Cfg w 0 0 RL.PNull 0 RL.fresh.
  Definition head_call (c : HSC.hcfg) : SpecHeader.out := SpecHeader.parse false false (HSC.hbuf c) (HSC.h_pos c) (HSC.h_m c).

  (** One request on the stream [w]: the callers read as they like (any
      number of reads, buffers moved or reused), the stages run on what
      they stored, and the request ends with [r].  A refusal by a header
      handler or by the header-line parser comes after the lines that were
      stored so far.  A stream on which a caller waits for more bytes has
      no result. *)
  Inductive WRun (w : list Z) : result -> Prop :=
  | WLine w1 c1 z : CL.LStar (line_init w1) c1 -> RL.r_rc (line_call c1) <> RL.NGX_AGAIN -> RL.r_rc (line_call c1) <> RL.NGX_OK ->
      w = CL.c_w c1 ++ z -> WRun w (RsLine (RL.r_rc (line_call c1)))
  | WHead09 w1 c1 z j : CL.LStar (line_init w1) c1 -> RL.r_rc (line_call c1) = RL.NGX_OK -> w = CL.c_w c1 ++ z ->
      JRun w [] j -> (j = Q.RefHost \/ exists t, j = Q.Acc09 t) -> WRun w (view w [] j [] [])
  | WHeader w1 c1 k1 c2 m z q0 q1 q2 q3 : CL.LStar (line_init w1) c1 -> RL.r_rc (line_call c1) = RL.NGX_OK -> RL.r_pos (line_call c1) = Some k1 ->
      HSC.HStar (head_start c1 k1) c2 -> head_call c2 = SpecHeader.OInval m -> w = stream c1 c2 (HSC.hbuf c2) z ->
      Q.Fresh q0 -> Q.LineStep w q0 q1 -> 1000 <= Q.rq_ver q1 -> Q.HostStep Srv V q1 (Some q2) ->
      Q.HeadStep Srv Call Disp (HSC.h_fs c2) q2 (Some q3) -> WRun w RsHeader
  | WHand w1 c1 k1 c2 z : CL.LStar (line_init w1) c1 -> RL.r_rc (line_call c1) = RL.NGX_OK -> RL.r_pos (line_call c1) = Some k1 ->
      HSC.HStar (head_start c1 k1) c2 -> w = stream c1 c2 (HSC.hbuf c2) z -> JRun w (HSC.h_fs c2) Q.RefHand -> WRun w RsHand
  | WPrh w1 c1 k1 c2 kh m z o : CL.LStar (line_init w1) c1 -> RL.r_rc (line_call c1) = RL.NGX_OK -> RL.r_pos (line_call c1) = Some k1 ->
      HSC.HStar (head_start c1 k1) c2 -> head_call c2 = SpecHeader.OHDone kh m -> w = stream c1 c2 (HSC.hbuf c2) z ->
      JRun w (HSC.h_fs c2) (Q.RefPrh o) -> WRun w (view w (HSC.h_fs c2) (Q.RefPrh o) [] [])
  | WAcc w1 c1 k1 c2 kh m r3 out e3 z q t o c : CL.LStar (line_init w1) c1 -> RL.r_rc (line_call c1) = RL.NGX_OK -> RL.r_pos (line_call c1) = Some k1 ->
      HSC.HStar (head_start c1 k1) c2 -> head_call c2 = SpecHeader.OHDone kh m -> w = stream c1 c2 r3 z ->
      JRun w (HSC.h_fs c2) (Q.Acc q t o c) -> BodyRun (Q.rq_cl q) (Q.rq_ch q) (HSC.hbuf c2) (kh + 1) r3 out e3 ->
      WRun w (view w (HSC.h_fs c2) (Q.Acc q t o c) out (skipn (Z.to_nat e3) (r3 ++ z))).

  (** An accepted request has a method: the pointers are there. *)
  Theorem method_ptrs s : RL.bytes_ok s -> RL.r_rc (pl s) = RL.NGX_OK ->
    exists a e, RL.s_rs (RL.r_st (pl s)) = RL.PAt a /\ RL.s_me (RL.r_st (pl s)) = RL.PAt e /\ 0 <= a <= e /\
      method_bytes s (RL.r_st (pl s)) = SpecProcessLine.seg s a (e + 1).
  Proof.
    intros B R. assert (H0 : 0 <= 0 <= SpecRequestLineProps.blen s) by (unfold SpecRequestLineProps.blen; lia).
    destruct (SpecRequestLineProps.ok_line s B 0 H0 R) as (k & a & e & u & v & ver & H). cbv zeta in H.
    destruct H as (_ & _ & _ & _ & _ & H1 & H2 & H3 & _). exists a, e. unfold method_bytes. rewrite H1, H2. auto.
  Qed.
End Obs.

(** ** The configuration changes the results (IV-F16)

    One CONNECT request, at the function models.  In nginx's default
    configuration every run refuses it with 405; with [allow_connect on]
    every run accepts it.  Neither is empty ([model_run]). *)
Definition ex_connect : list Z := RL.str ("CONNECT a:443 HTTP/1.1" ++ String (Ascii.ascii_of_nat 13) (String (Ascii.ascii_of_nat 10) ""))%string.
Definition ex_host : list S.line := [(RL.str "Host"%string, RL.str "a:443"%string)].

Theorem connect_configured :
  let M C := Q.JRun C Q.any_srv gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep ex_connect ex_host in
  (exists j, M Q.conf_default j) /\ (forall j, M Q.conf_default j -> view ex_connect ex_host j [] [] = RsPrh (Some 405)) /\
  (exists j, M Q.conf_connect_on j) /\ (forall j, M Q.conf_connect_on j -> exists r, view ex_connect ex_host j [] [] = RsAcc r [] [] /\ lo_target (ob_line r) = RL.str "a:443"%string).
Proof.
  cbv zeta.
  assert (B : Forall ST.isb ex_connect) by (apply ST.all_isb; vm_compute; reflexivity).
  assert (L : Forall bytes_line ex_host) by (repeat constructor; discriminate).
  assert (R : RL.r_rc (pl ex_connect) = RL.NGX_OK) by (vm_compute; reflexivity).
  pose proof (g_calls no_mod gT (S.run_table_exists no_mod)) as CS.
  assert (M : RL.s_method (RL.r_st (pl ex_connect)) = P.NGX_HTTP_CONNECT) by (vm_compute; reflexivity).
  assert (Late : exists o, sem_fun no_mod true 0 0 ex_connect ex_host = Some (Q.RefPrh o)) by (eexists; vm_compute; reflexivity).
  destruct Late as [o0 Late].
  assert (G : forall C a j, (forall b, Q.cf_lookup C b -> b = true) -> (forall a', Q.cf_connect C a' -> a' = a) ->
    Q.JRun C Q.any_srv gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep ex_connect ex_host j ->
    option_map blur (sem_fun no_mod true a 0 ex_connect ex_host) = Some (blur j)).
  { intros C a j CL CC J. destruct (run_is_fun _ _ _ _ _ _ _ _ _ CS _ _ _ J) as (vs & a' & n & E & A).
    assert (N : match j with Q.RefPrh _ | Q.Acc _ _ _ _ => True | _ => False end).
    { pose proof (same_stage _ _ _ _ _ _ _ _ _ _ _ E Late) as X. destruct j; try discriminate X; exact I. }
    assert (A' : (n = 0 -> vs = true) /\ a' = a).
    { destruct j; try contradiction N; cbn [Asked] in A; destruct A as [A1 A2]; (split; [intros Z0; exact (CL _ (A1 Z0))|exact (CC _ (A2 M))]). }
    destruct A' as [A1 ->]. rewrite <- (srv_free no_mod vs a n ex_connect ex_host A1), E. reflexivity. }
  split; [apply model_run; try assumption; [reflexivity|exists 0; reflexivity]|]. split.
  { intros j J. rewrite <- view_blur. specialize (G Q.conf_default 0 j (fun b H => H) (fun a H => H) J).
    vm_compute (option_map blur _) in G. injection G as <-. reflexivity. }
  split; [apply model_run; try assumption; [reflexivity|exists 1; reflexivity]|].
  intros j J. rewrite <- view_blur. specialize (G Q.conf_connect_on 1 j (fun b H => H) (fun a H => H) J).
  assert (G' : exists q t o c, blur j = Q.Acc q t o c /\ t = RL.str "a:443"%string).
  { destruct (sem_fun no_mod true 1 0 ex_connect ex_host) as [j'|] eqn:E; [|discriminate G]. injection G as <-.
    revert E. vm_compute. injection 1 as <-. do 4 eexists. split; reflexivity. }
  destruct G' as (q & t & o & c & -> & ->). eexists. split; reflexivity.
Qed.

(** ** From bytes, not empty *)

Local Open Scope string_scope.
Definition crlf : string := String (Ascii.ascii_of_nat 13) (String (Ascii.ascii_of_nat 10) "").
(** A request with a body, and the first bytes of what comes after it. *)
Definition ex_post : list Z :=
  RL.str ("POST http://a/p HTTP/1.1" ++ crlf ++ "Host: a" ++ crlf ++ "Content-Length: 2" ++ crlf ++ crlf ++ "hiGET").
Local Close Scope string_scope.

Definition ex_post_obs : obs :=
  mkObs (mkLobs 8 (RL.str "POST"%string) 1001 (RL.str "http://a/p"%string) (RL.str "/p"%string))
    [(RL.str "Host"%string, RL.str "a"%string); (RL.str "Content-Length"%string, RL.str "2"%string)]
    (Some (RL.str "a"%string)) (Some (RL.str "2"%string)) None 0 2 0 (BdLength 2) false.

(** At the function models, read at once. *)
Theorem wire_example :
  WRun Q.conf_default Q.any_srv gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep ex_post (RsAcc ex_post_obs (RL.str "hi"%string) (RL.str "GET"%string)).
Proof.
  set (ls := ob_fields ex_post_obs).
  assert (B : Forall ST.isb ex_post) by (apply ST.all_isb; vm_compute; reflexivity).
  assert (L : Forall bytes_line ls) by (repeat constructor; discriminate).
  destruct (model_run Q.conf_default ex_post ls eq_refl (ex_intro _ 0 eq_refl) B L) as [j J]; [vm_compute; reflexivity|].
  pose proof (g_calls no_mod gT (S.run_table_exists no_mod)) as CS.
  destruct (run_is_fun _ _ _ _ _ _ _ _ _ CS _ _ _ J) as (vs & a & n & E & A).
  assert (Late : exists q t o c, sem_fun no_mod true 0 0 ex_post ls = Some (Q.Acc q t o c)) by (do 4 eexists; vm_compute; reflexivity).
  destruct Late as (q0 & t0 & o0 & c0 & Late).
  pose proof (same_stage _ _ _ _ _ _ _ _ _ _ _ E Late) as X.
  assert (A1 : (n = 0 -> vs = true) /\ (RL.s_method (RL.r_st (pl ex_post)) = P.NGX_HTTP_CONNECT -> a = 0)) by (destruct j; try discriminate X; exact A).
  destruct A1 as [A1 A2].
  assert (A3 : view ex_post ls j (RL.str "hi"%string) (RL.str "GET"%string) = RsAcc ex_post_obs (RL.str "hi"%string) (RL.str "GET"%string)).
  { assert (G : option_map blur (sem_fun no_mod vs a n ex_post ls) = option_map blur (sem_fun no_mod true a 0 ex_post ls)) by exact (srv_free no_mod vs a n ex_post ls A1).
    rewrite E in G. rewrite <- view_blur. cbn [option_map] in G.
    destruct (sem_fun no_mod true a 0 ex_post ls) as [j'|] eqn:E'; [|discriminate G]. injection G as ->. rewrite view_blur.
    revert E'. vm_compute. injection 1 as <-. reflexivity. }
  destruct j as [| |o|t|q t o c]; try discriminate X; [discriminate A3|]. clear X.
  assert (R : Q.rq_cl q = 2 /\ Q.rq_ch q = 0).
  { cbn [view obs_of] in A3. injection A3. intros. split; assumption. }
  destruct R as [R1 R2]. rewrite <- A3.
  set (c1 := line_init ex_post).
  set (k1 := 26). set (h0 := head_start c1 k1).
  assert (S1 : exists c2, HSC.HStar h0 c2 /\ HSC.h_w c2 = HSC.h_w h0 /\ HSC.h_d c2 = 0 /\ HSC.h_fs c2 = ls /\ exists m, head_call c2 = SpecHeader.OHDone 55 m).
  { eexists. split.
    - eapply HSC.HS1; [eapply HSC.HLine; [vm_compute; reflexivity|do 5 eexists; repeat split]|].
      eapply HSC.HS1; [eapply HSC.HLine; [vm_compute; reflexivity|do 5 eexists; repeat split]|]. apply HSC.HS0.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. eexists. vm_compute. reflexivity. }
  destruct S1 as (c2 & S1 & W2 & D2 & F2 & m & H2).
  assert (B2 : HSC.hbuf c2 = ex_post) by (unfold HSC.hbuf; rewrite W2, D2; reflexivity).
  rewrite <- F2 in J |- *.
  set (b := BSC.LC ex_post 0 58 0 (RL.str "hi"%string)).
  apply (WAcc _ _ _ _ _ _ _ _ ex_post ex_post c1 k1 c2 55 m ex_post (RL.str "hi"%string) 58 [] q t o c).
  - apply CL.LS0.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exact S1.
  - exact H2.
  - unfold stream. rewrite D2, app_nil_r. reflexivity.
  - exact J.
  - rewrite R1, R2, B2. change 58 with (BSC.l_d b + BSC.l_p b).
    apply (BRLength 2 0 ex_post (55 + 1) b); [discriminate|lia| |reflexivity].
    eapply BSC.LB1; [apply (BSC.LTake _ 2); [cbn; lia|vm_compute; discriminate]|]. apply BSC.LB0.
Qed.
