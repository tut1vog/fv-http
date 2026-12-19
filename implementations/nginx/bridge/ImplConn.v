(** * IR02 - IR06: one nginx HTTP/1.1 connection, at the implementation level

    [ChainTrace.JStep] is the model: hop 1 (client -> nginx) and hop 2
    (nginx -> back end) as two [CompTrace] states, nginx's reads given by
    the reader [ngx_close_mr lim early] on the bytes it has in hand, its
    writes by [fwd_of], i.e. [Pair.ngx_fwd] serialised by [qw_bytes_sp].

    Here is the same connection as nginx runs it ([cst], [CStep]), with
    state in the shape the C code keeps it:

    - the client ([kst]): what it has written ([k_fwd], [k_tail]) and how
      far the bytes have reached nginx's socket ([k_net]) -- the kernel's
      receive queue, which the model does not have;
    - nginx ([nst]): its buffer as C byte values, [b->start .. b->last]
      ([n_in], everything [recv()] returned, in order) and [b->pos]
      ([n_pos]); the requests it committed ([n_reqs], as [ImplDecide.creq]);
      whether it closed the client connection; the requests it forwarded
      ([n_fq]) and the bytes it wrote upstream ([n_out]);
    - the back end ([ust]): it reads the bytes nginx wrote, [n_out], with
      any reader [mr2] on bytes.

    nginx's steps: [recv()] of any number of the bytes that reached the
    socket (IR04: any fragmentation), one call of the request decision
    [ImplDecide.c_req] on [b->pos .. b->last] (accept: commit, forward with
    [cwrite] -- [ngx_http_proxy_create_request]'s buffer then the body,
    with the target it copies, [r->unparsed_uri] ([ImplTarget.c_uri]) --
    and keep or close the connection; refuse: close), or a close.

    - IR02 [alpha]: the abstraction to [ChainTrace.jst]; [CInv]: the
      concrete facts it rests on (the buffer is the delivered prefix of
      the client's bytes, [n_out] is the [qw_bytes_sp] carrier of the
      forwarded requests);
    - IR03 [csim]: every concrete step is either invisible to the model
      (socket delivery) or one [JStep]; [creach_jreach]: every reachable
      concrete state is the image of a reachable model state;
    - IR04 [cbuf_avail], [recv_any_split]: what nginx parses is the
      delivered bytes it has not consumed, however [recv()] split them;
    - IR05 [cstep_closed], [cstar_closed_frozen]: once nginx has closed the
      client connection (refusal, close after the request, or any close)
      it commits, forwards and writes nothing more;
    - IR06 [cwrite_bridge]: the bytes the C writer produces for a request
      nginx accepted are [qw_bytes_sp] of [fwd_of] of its abstraction
      ([BridgeProxyRequest.create_request_bridge]).

    The model premise that nginx forwards only requests passing
    [ngx_fwd_ok] (otherwise [JStop]) is not a step of nginx: nginx always
    forwards what it accepted.  It becomes a hypothesis on the run
    ([Fwdable] for every committed request, [creach_jreach]); runs that
    break it are outside the refinement (IR08).  [Fwdable] also asks for
    an origin-form target: on an absolute-form one nginx forwards only
    the path ([ImplTarget.c_req_abs_target]), while the model's [fwd_of]
    forwards the target it read. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace ClosePolicy.
From FvHttp Require NgxPolicy Middle.
From NginxFV Require SpecProxyRequest.
From FvNgxBridge Require ReqLineStep BridgeProxyRequest ImplDecide ImplTarget HeaderLowcase.
Import ListNotations.

Module W := NginxFV.SpecProxyRequest.
Module D := FvNgxBridge.ImplDecide.
Module T := FvNgxBridge.ImplTarget.
Abbreviation zs := ReqLineStep.zs.
Abbreviation bs := D.bs.

(** ** List facts *)

Lemma length_zs_eq (a : list Z) b : a = ReqLineStep.zs b -> length a = length b.
Proof. intros ->. apply length_map. Qed.

Lemma length_zs x : length (zs x) = length x.
Proof. apply length_map. Qed.

Lemma length_bs l : length (bs l) = length l.
Proof. apply length_map. Qed.

Lemma firstn_ext_app {X} (l z : list X) n : n <= length l -> firstn n (l ++ z) = firstn n l.
Proof. intros H. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.

Lemma firstn_split {X} (l : list X) a d : a <= d -> firstn d l = firstn a l ++ firstn (d - a) (skipn a l).
Proof.
  revert a d. induction l as [|x l IH]; intros a d H.
  - rewrite !firstn_nil, skipn_nil, firstn_nil. reflexivity.
  - destruct a as [|a]; [cbn; rewrite Nat.sub_0_r; reflexivity|].
    destruct d as [|d]; [lia|]. cbn. f_equal. apply IH. lia.
Qed.

#[local] Opaque D.lim.
Section Conn.
  Variable early : bytes -> bytes -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable mr2 : mreader request byte.

  (** ** IR06: what nginx writes upstream *)

  (** [h->lowcase_key], which [ngx_http_process_request_headers] fills
      in from what the header parser left; [HeaderLowcase.hcaller_lowcase]
      shows it is this for every field kept (IR2-T6).  [CAccept] writes
      the keys the C model computes ([cwrite_k], [HeaderLowcase.c_keys]);
      [cwrite_k_bridge] brings them back to this (AD2-04). *)
  Definition t_lowcase (n : list Z) : list Z := zs (lower (bs n)).

  Definition c_hdrz (f : list Z * list Z) : W.hdr := W.Hdr (fst f) (snd f) (t_lowcase (fst f)).

  (** The buffer [ngx_http_proxy_create_request] fills in the default
      configuration, then the request body bufs it links after it. *)
  Definition cwrite (q : D.creq) : list Z :=
    W.request (W.proxy_vf 0 1 (Z.of_nat (length (D.c_body q))) false) W.default_hidden
      (D.c_m q) (D.c_t q) (zs hostv) (W.default_entries 0 1) (map c_hdrz (D.c_fs q)) ++ D.c_body q.

  (** The same buffer with each field's [h->lowcase_key] as nginx
      computed it ([HeaderLowcase.c_keys]), not as [t_lowcase] says it
      is: what [CAccept] writes (AD2-04). *)
  Definition c_hdrk (p : (list Z * list Z) * list Z) : W.hdr := W.Hdr (fst (fst p)) (snd (fst p)) (snd p).

  Definition cwrite_k (q : D.creq) (ks : list (list Z)) : list Z :=
    W.request (W.proxy_vf 0 1 (Z.of_nat (length (D.c_body q))) false) W.default_hidden
      (D.c_m q) (D.c_t q) (zs hostv) (W.default_entries 0 1) (map c_hdrk (combine (D.c_fs q) ks)) ++ D.c_body q.

  Lemma cwrite_k_eq q ks : ks = map (fun f => t_lowcase (fst f)) (D.c_fs q) -> cwrite_k q ks = cwrite q.
  Proof.
    intros ->. unfold cwrite_k, cwrite. do 2 f_equal.
    induction (D.c_fs q) as [|f fs IH]; [reflexivity|]. cbn [map combine]. rewrite IH. reflexivity.
  Qed.

  (** The keys nginx computed on a buffer it accepted are [t_lowcase] of
      the names ([HeaderLowcase.c_keys_bridge]). *)
  Lemma cwrite_k_bridge x q r c t : D.c_req early (zs x) = D.CAcc q r c ->
    cwrite_k (T.set_t q t) (HeaderLowcase.c_keys (zs x)) = cwrite (T.set_t q t).
  Proof. intros E. apply cwrite_k_eq. exact (HeaderLowcase.c_keys_bridge early x q r c E). Qed.

  (** The model's write for a request nginx committed. *)
  Definition fw (q : D.creq) : qwrite := fwd_of hostv true part (D.areq q).

  (** A request as the C decision produces it: byte values throughout. *)
  Definition Enc (q : D.creq) : Prop :=
    exists m t v fs b, q = D.CReq (zs m) (zs t) v (map (D.zpair) fs) (zs b).

  Lemma c_req_enc_shape x q r c : D.c_req early (zs x) = D.CAcc q r c -> Enc q /\ r = zs (bs r).
  Proof.
    rewrite D.c_req_enc. unfold NgxPolicy.ngx_full_mr_close.
    destruct (NgxReq.ngx_req D.lim x) as [m t v fs b r0 c0| |]; try discriminate.
    cbn [D.cenc]. intros H. injection H as <- <- _.
    split; [exists m, t, (D.venc v), fs, b; reflexivity|]. rewrite D.bs_zs. reflexivity.
  Qed.

  Theorem cwrite_bridge q :
    Enc q -> hostv <> [] -> (Z.of_nat (length (D.c_body q)) < 10 ^ 64)%Z ->
    cwrite q = zs (qw_bytes_sp (fw q)).
  Proof.
    intros (m & t & v & fs & b & ->) Hh Hb. cbn [D.c_body] in Hb. rewrite length_zs in Hb.
    unfold cwrite, fw, fwd_of, D.areq. cbn [D.c_m D.c_t D.c_v D.c_fs D.c_body Spec.req_method
      Spec.req_target Spec.req_fields Spec.req_body].
    rewrite !D.bs_zs. unfold D.zpair. rewrite D.bpair_zs, length_zs.
    rewrite <- (BridgeProxyRequest.create_request_bridge 0 1 hostv part m t fs (Middle.chunked_of fs) b ltac:(discriminate) Hh Hb).
    f_equal. f_equal. rewrite map_map. apply map_ext. intros [n w].
    unfold c_hdrz, t_lowcase, BridgeProxyRequest.c_hdr. cbn [fst snd]. rewrite D.bs_zs. reflexivity.
  Qed.

  (** ** IR02: the concrete state *)

  Record kst := K { k_fwd : list qwrite; k_tail : bytes; k_fclosed : bool; k_net : nat }.
  Record nst := Nn { n_in : list Z; n_pos : nat; n_reqs : list D.creq; n_closed : bool;
                     n_fq : list D.creq; n_out : list Z }.
  Record ust := U { u_dlv : nat; u_got : list request; u_pos : nat; u_bclosed : bool }.
  Record cst := C { ck : kst; cn : nst; cu : ust }.

  Definition cinit : cst := C (K [] [] false 0) (Nn [] 0 [] false [] []) (U 0 [] 0 false).

  (** The client's bytes on the wire. *)
  Definition cwire (k : kst) : bytes := flat_map qw_bytes (k_fwd k) ++ k_tail k.

  (** [b->pos .. b->last]: what nginx parses. *)
  Definition cbuf (n : nst) : list Z := skipn (n_pos n) (n_in n).

  (** What the back end has in hand. *)
  Definition cavail2 (n : nst) (u : ust) : bytes := firstn (u_dlv u - u_pos u) (skipn (u_pos u) (bs (n_out n))).

  (** *** The steps *)
  Inductive CStep : cst -> cst -> Prop :=
  (* the client *)
  | CWrite fw0 tl net n u w : qw_ok w ->
      CStep (C (K fw0 tl false net) n u) (C (K (fw0 ++ [w]) tl false net) n u)
  | CAbort fw0 tl net n u w j : qw_ok w -> j < length (qw_bytes w) ->
      CStep (C (K fw0 tl false net) n u) (C (K fw0 (firstn j (qw_bytes w)) true net) n u)
  (* the network delivers to nginx's socket *)
  | CNet k n u d : k_net k <= d -> d <= length (cwire k) ->
      CStep (C k n u) (C (K (k_fwd k) (k_tail k) (k_fclosed k) d) n u)
  (* nginx: recv() *)
  | CRecv k n u d : n_closed n = false -> length (n_in n) <= d -> d <= k_net k ->
      CStep (C k n u)
        (C k (Nn (n_in n ++ zs (firstn (d - length (n_in n)) (skipn (length (n_in n)) (cwire k))))
                 (n_pos n) (n_reqs n) false (n_fq n) (n_out n)) u)
  (* nginx: the request is complete; commit, forward, keep or close *)
  | CAccept k n u q r c : n_closed n = false -> D.c_req early (cbuf n) = D.CAcc q r c ->
      CStep (C k n u)
        (C k (Nn (n_in n) (n_pos n + (length (cbuf n) - length r)) (n_reqs n ++ [q]) c
                 (n_fq n ++ [q]) (n_out n ++ cwrite_k (T.set_t q (T.c_uri (cbuf n))) (HeaderLowcase.c_keys (cbuf n)))) u)
  (* nginx: the request is refused (error page, then close) *)
  | CReject k n u : n_closed n = false -> D.c_req early (cbuf n) = D.CRej ->
      CStep (C k n u) (C k (Nn (n_in n) (n_pos n) (n_reqs n) true (n_fq n) (n_out n)) u)
  (* nginx: any other close (timeout, lingering close, shutdown) *)
  | CClose k n u :
      CStep (C k n u) (C k (Nn (n_in n) (n_pos n) (n_reqs n) true (n_fq n) (n_out n)) u)
  (* the back end *)
  | CUDeliver k n u d : u_dlv u <= d -> d <= length (n_out n) ->
      CStep (C k n u) (C k n (U d (u_got u) (u_pos u) (u_bclosed u)))
  | CURead k n u q r c : u_bclosed u = false -> mr2 (cavail2 n u) = MAcc q r c ->
      CStep (C k n u) (C k n (U (u_dlv u) (u_got u ++ [q]) (u_pos u + (length (cavail2 n u) - length r)) c))
  | CURej k n u : u_bclosed u = false -> mr2 (cavail2 n u) = MRej ->
      CStep (C k n u) (C k n (U (u_dlv u) (u_got u) (u_pos u) true))
  | CUClose k n u :
      CStep (C k n u) (C k n (U (u_dlv u) (u_got u) (u_pos u) true)).

  Inductive CReach : cst -> Prop :=
  | CRInit : CReach cinit
  | CRStep c c' : CReach c -> CStep c c' -> CReach c'.

  (** *** The abstraction *)
  Definition alpha (c : cst) : jst :=
    J (St byte qwrite request (k_fwd (ck c)) (k_tail (ck c)) (k_fclosed (ck c)) (length (n_in (cn c)))
          (map D.areq (n_reqs (cn c))) (n_pos (cn c)) (n_closed (cn c)))
      (St byte qwrite request (map fw (n_fq (cn c))) [] false (u_dlv (cu c)) (u_got (cu c)) (u_pos (cu c))
          (u_bclosed (cu c))).

  Definition CInv (c : cst) : Prop :=
    n_in (cn c) = zs (firstn (length (n_in (cn c))) (cwire (ck c))) /\
    length (n_in (cn c)) <= k_net (ck c) /\ k_net (ck c) <= length (cwire (ck c)) /\
    (k_tail (ck c) = [] \/ k_fclosed (ck c) = true) /\
    n_out (cn c) = zs (flat_map qw_bytes_sp (map fw (n_fq (cn c)))).

  (** What nginx may forward in the model: it passes [ngx_fwd_ok], its
      body fits [ngx_sprintf "%O"]'s 64-digit bound, and its target is
      origin-form, so the one nginx forwards is the one it read. *)
  Definition Fwdable (q : D.creq) : Prop :=
    ok_of hostv (D.areq q) = true /\ (Z.of_nat (length (D.c_body q)) < 10 ^ 64)%Z /\ T.is_origin q = true.

  (** ** IR04: the bytes nginx parses *)

  Lemma cbuf_avail c : CInv c ->
    cbuf (cn c) = zs (avail byte qwrite request qw_bytes (j1 (alpha c))).
  Proof.
    intros (Hin & _). unfold cbuf, avail, wire. cbn [alpha j1 s_dlv s_pos s_fwd s_tail].
    rewrite Hin at 1. unfold ReqLineStep.zs. rewrite skipn_map, skipn_firstn_comm. reflexivity.
  Qed.

  Lemma cavail2_avail c : CInv c ->
    cavail2 (cn c) (cu c) = avail byte qwrite request qw_bytes_sp (j2 (alpha c)).
  Proof.
    intros (_ & _ & _ & _ & Ho). unfold cavail2, avail, wire. cbn [alpha j2 s_dlv s_pos s_fwd s_tail].
    rewrite Ho, D.bs_zs, app_nil_r. reflexivity.
  Qed.

  (** The model reader on the bytes in hand is the C decision, abstracted. *)
  Lemma mr1_cbuf c : CInv c ->
    ChainTrace.mr1 D.lim early (avail byte qwrite request qw_bytes (j1 (alpha c))) = D.aout (D.c_req early (cbuf (cn c))).
  Proof.
    intros I. unfold ChainTrace.mr1. rewrite ngx_close_mr_eq, (cbuf_avail c I), D.c_req_refines. reflexivity.
  Qed.

  (** Receiving [d1] bytes and then [d2] fills the buffer exactly as
      receiving all of them at once: the buffer is a prefix of the
      client's bytes, however [recv()] cut it. *)
  Theorem recv_any_split (inb : list Z) (wire : bytes) d :
    inb = zs (firstn (length inb) wire) -> length inb <= d -> d <= length wire ->
    let inb' := inb ++ zs (firstn (d - length inb) (skipn (length inb) wire)) in
    inb' = zs (firstn d wire) /\ length inb' = d.
  Proof.
    intros Hin H1 H2. cbv zeta.
    assert (E : firstn d wire = firstn (length inb) wire ++ firstn (d - length inb) (skipn (length inb) wire))
      by (apply firstn_split; exact H1).
    split.
    - rewrite E. unfold ReqLineStep.zs. rewrite map_app. f_equal. exact Hin.
    - rewrite length_app, length_zs, length_firstn, length_skipn. lia.
  Qed.

  (** ** IR03: simulation *)

  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.

  Abbreviation JStepM := (JStep D.lim early hostv true part mr2).
  Abbreviation JReachM := (JReach D.lim early hostv true part mr2).

  Ltac st_eq := cbn [alpha j1 j2 ck cn cu k_fwd k_tail k_fclosed k_net n_in n_pos n_reqs n_closed n_fq n_out
                     u_dlv u_got u_pos u_bclosed s_fwd s_tail s_fclosed s_dlv s_got s_pos s_bclosed].

  Theorem csim c c' : CStep c c' -> CInv c ->
    (forall q, In q (n_reqs (cn c')) -> Fwdable q) ->
    CInv c' /\ (alpha c' = alpha c \/ JStepM (alpha c) (alpha c')).
  Proof.
    intros St Ic Fa. pose proof Ic as (Hin & Hnet1 & Hnet2 & Htl & Hout).
    destruct St as [fw0 tl net n u w Pw|fw0 tl net n u w j Pw Lj|k n u d L1 L2|k n u d Cl L1 L2
                   |k n u q r cl Cl E|k n u Cl E|k n u|k n u d L1 L2|k n u q r cl B E|k n u B E|k n u];
      cbn [ck cn cu k_fwd k_tail k_fclosed k_net n_in n_pos n_reqs n_closed n_fq n_out u_dlv u_got u_pos u_bclosed] in *.
    - (* client write *)
      destruct Htl as [-> | Hf]; [|discriminate].
      assert (Ew : cwire (K (fw0 ++ [w]) [] false net) = cwire (K fw0 [] false net) ++ qw_bytes w)
        by (unfold cwire; cbn; rewrite flat_map_app; cbn; rewrite !app_nil_r; reflexivity).
      split.
      + unfold CInv. st_eq. rewrite Ew, firstn_ext_app by lia.
        split; [exact Hin|]. split; [exact Hnet1|]. split; [rewrite length_app; lia|]. split; [left; reflexivity|exact Hout].
      + right. apply JFront with (e := EWrite qwrite w); [exact I|].
        apply SWrite; [exact Pw|reflexivity].
    - (* client abort *)
      destruct Htl as [-> | Hf]; [|discriminate].
      assert (Ew : cwire (K fw0 (firstn j (qw_bytes w)) true net) = cwire (K fw0 [] false net) ++ firstn j (qw_bytes w))
        by (unfold cwire; cbn; rewrite app_nil_r; reflexivity).
      split.
      + unfold CInv. st_eq. rewrite Ew, firstn_ext_app by lia.
        split; [exact Hin|]. split; [exact Hnet1|]. split; [rewrite length_app; lia|]. split; [right; reflexivity|exact Hout].
      + right. apply JFront with (e := EAbort qwrite w j); [exact I|].
        apply SAbort; [exact Pw|reflexivity|exact Lj].
    - (* socket delivery: invisible to the model *)
      split; [|left; reflexivity].
      assert (Ew : cwire (K (k_fwd k) (k_tail k) (k_fclosed k) d) = cwire k) by reflexivity.
      unfold CInv. st_eq. rewrite Ew. split; [exact Hin|]. split; [lia|]. split; [lia|]. split; assumption.
    - (* recv() *)
      destruct (recv_any_split (n_in n) (cwire k) d Hin L1 ltac:(lia)) as [E1 E2].
      split.
      + unfold CInv. st_eq. rewrite E2. split; [exact E1|]. split; [lia|]. split; [lia|]. split; assumption.
      + right. destruct n as [inb pos reqs cl0 fq out]. cbn in Cl. subst cl0. cbn [n_in n_pos n_reqs n_closed n_fq n_out] in *.
        unfold alpha. st_eq. rewrite E2.
        apply JFront with (e := EDeliver qwrite d); [exact I|].
        apply SDeliver; cbn [s_dlv]; [lia|]. unfold wire. cbn [s_fwd s_tail carrier]. unfold cwire in *. unfold carrier. lia.
    - (* accept *)
      assert (Fq : Fwdable q) by (apply Fa; cbn; apply in_or_app; right; left; reflexivity).
      destruct Fq as (Ok & Bd & Ho).
      pose proof (cbuf_avail (C k n u) Ic) as Eb. cbn [cn] in Eb.
      rewrite Eb in E. destruct (c_req_enc_shape _ _ _ _ E) as [Enq Er].
      assert (Ew : cwrite_k (T.set_t q (T.c_uri (cbuf n))) (HeaderLowcase.c_keys (cbuf n)) = cwrite q).
      { rewrite Eb, (cwrite_k_bridge _ _ _ _ _ E), (proj1 (T.c_uri_bridge _ _ _ _ _ E)). fold (T.fwq q).
        destruct Enq as (m0 & t0 & v0 & fs0 & b0 & Eq0).
        rewrite (T.fwq_origin q t0); [reflexivity| |exact Ho]. rewrite Eq0. reflexivity. }
      assert (M1 := mr1_cbuf (C k n u) Ic). cbn [cn] in M1. rewrite Eb, E in M1. cbn [D.aout] in M1.
      rewrite <- Eb in E.
      split.
      + unfold CInv. st_eq. split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [assumption|].
        rewrite Ew, Hout, (cwrite_bridge q Enq Hh Bd), map_app, flat_map_app. cbn [flat_map].
        rewrite ?app_nil_r. rewrite ReqLineStep.zs_app. cbn [map flat_map]. rewrite app_nil_r. reflexivity.
      + right. destruct n as [inb pos reqs cl0 fq out]. cbn in Cl. subst cl0. cbn [n_in n_pos n_reqs n_closed n_fq n_out] in *; cbn [n_in n_pos n_reqs n_closed n_fq n_out].
        rewrite (length_zs_eq _ _ Eb), <- (length_bs r).
        unfold alpha. st_eq. rewrite !map_app. cbn [map].
        eapply JFwd with (q := D.areq q).
        * cbn [map]. apply SReadAcc; [reflexivity|exact M1].
        * reflexivity.
        * exact Ok.
        * apply SWrite; [exact (fwd_of_ok hostv true part (D.areq q) Hp Ok)|reflexivity].
    - (* refuse *)
      pose proof (mr1_cbuf (C k n u) Ic) as M1. cbn [cn] in M1. rewrite E in M1. cbn [D.aout] in M1.
      split; [unfold CInv; st_eq; split; [exact Hin|]; split; [lia|]; split; [lia|]; split; assumption|].
      right. destruct n as [inb pos reqs cl0 fq out]. cbn in Cl. subst cl0. cbn [n_in n_pos n_reqs n_closed n_fq n_out] in *; cbn [n_in n_pos n_reqs n_closed n_fq n_out]. unfold alpha. st_eq.
      apply JMidRead; [|reflexivity].
      apply SReadRej; [reflexivity|exact M1].
    - (* close *)
      split; [unfold CInv; st_eq; split; [exact Hin|]; split; [lia|]; split; [lia|]; split; assumption|].
      right. unfold alpha. st_eq. apply JMidClose.
      apply SBClose.
    - (* back end: delivery *)
      split; [unfold CInv; st_eq; split; [exact Hin|]; split; [lia|]; split; [lia|]; split; assumption|].
      right. unfold alpha. st_eq. apply JBack with (e := EDeliver qwrite d); [exact I|].
      apply SDeliver; cbn [s_dlv]; [exact L1|].
      unfold wire. cbn [s_fwd s_tail carrier]. rewrite app_nil_r. unfold carrier.
      rewrite <- (length_zs (flat_map _ _)), <- Hout. exact L2.
    - (* back end: read *)
      pose proof (cavail2_avail (C k n u) Ic) as Ea. cbn [cn cu] in Ea.
      split; [unfold CInv; st_eq; split; [exact Hin|]; split; [lia|]; split; [lia|]; split; assumption|].
      right. unfold alpha. st_eq. apply JBack with (e := ERead qwrite); [exact I|].
      rewrite Ea in E |- *. cbn [alpha j2] in Ea, E |- *.
      apply SReadAcc; [exact B|exact E].
    - pose proof (cavail2_avail (C k n u) Ic) as Ea. cbn [cn cu] in Ea.
      split; [unfold CInv; st_eq; split; [exact Hin|]; split; [lia|]; split; [lia|]; split; assumption|].
      right. unfold alpha. st_eq. apply JBack with (e := ERead qwrite); [exact I|].
      rewrite Ea in E. cbn [alpha j2] in E.
      apply SReadRej; [exact B|exact E].
    - split; [unfold CInv; st_eq; split; [exact Hin|]; split; [lia|]; split; [lia|]; split; assumption|].
      right. unfold alpha. st_eq. apply JBack with (e := EBClose qwrite); [exact I|].
      apply SBClose.
  Qed.

  (** Committed requests only grow. *)
  Lemma cstep_reqs c c' : CStep c c' -> exists l, n_reqs (cn c') = n_reqs (cn c) ++ l.
  Proof. intros St. destruct St; cbn; eexists; first [rewrite app_nil_r; reflexivity | reflexivity]. Qed.

  Lemma cinv_init : CInv cinit.
  Proof. unfold CInv, cinit, cwire. cbn. repeat split; auto. Qed.

  Lemma alpha_init : alpha cinit = jinit.
  Proof. reflexivity. Qed.

  (** [creach_jreach]: a run of nginx in which every request it
      committed could be forwarded in the model is, seen through [alpha],
      a run of the model. *)
  Theorem creach_jreach c : CReach c -> (forall q, In q (n_reqs (cn c)) -> Fwdable q) ->
    CInv c /\ JReachM (alpha c).
  Proof.
    induction 1 as [|c c' R IH St]; intros Fa.
    - split; [exact cinv_init|rewrite alpha_init; apply JRInit].
    - destruct (cstep_reqs c c' St) as [l El].
      destruct IH as [I J0].
      { intros q Hq. apply Fa. rewrite El. apply in_or_app. left. exact Hq. }
      destruct (csim c c' St I Fa) as [I' [E|J1]].
      + split; [exact I'|rewrite E; exact J0].
      + split; [exact I'|exact (JRStep _ _ _ _ _ _ _ _ J0 J1)].
  Qed.

  (** ** IR05: errors and close *)

  Inductive CStar : cst -> cst -> Prop :=
  | CS0 c : CStar c c
  | CS1 c c' c'' : CStep c c' -> CStar c' c'' -> CStar c c''.

  (** A refusal closes the connection, and so does an accepted request
      nginx will not keep the connection for. *)
  Lemma reject_closes k n u : n_closed n = false -> D.c_req early (cbuf n) = D.CRej ->
    exists c', CStep (C k n u) c' /\ n_closed (cn c') = true /\ n_reqs (cn c') = n_reqs n /\ n_out (cn c') = n_out n.
  Proof. intros Cl E. eexists. split; [apply CReject; assumption|]. cbn. auto. Qed.

  Lemma cstep_closed c c' : CStep c c' -> n_closed (cn c) = true ->
    n_closed (cn c') = true /\ n_reqs (cn c') = n_reqs (cn c) /\ n_fq (cn c') = n_fq (cn c) /\
    n_out (cn c') = n_out (cn c).
  Proof. intros St H. destruct St; cbn in *; try congruence; auto. Qed.

  (** Once nginx has closed the client connection it commits, forwards
      and writes nothing more, whatever the client, the network and the
      back end do. *)
  Theorem cstar_closed_frozen c c' : CStar c c' -> n_closed (cn c) = true ->
    n_closed (cn c') = true /\ n_reqs (cn c') = n_reqs (cn c) /\ n_fq (cn c') = n_fq (cn c) /\
    n_out (cn c') = n_out (cn c).
  Proof.
    induction 1 as [c|c c1 c2 St _ IH]; intros H; [auto|].
    destruct (cstep_closed c c1 St H) as (H1 & E1 & E2 & E3).
    destruct (IH H1) as (H2 & F1 & F2 & F3). rewrite F1, F2, F3. auto.
  Qed.
End Conn.
