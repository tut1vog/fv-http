(** * PC71–PC79, PC-F14: an implementation-level nginx connection, and its evidence against [CNStep]

    PC-III-A ([PCEvid]) asks four local obligations of an implementation
    against nginx's connection model [PCNginxComp.CNStep]; PC-III-B1/B2
    built the request decision from the caller state machines.  This
    file is the connection level (PC-III-B3).

    The layers are kept apart:

      nginx C  --(review: docs/pc.md#pc72, rows N5 N6 N7 N13)-->  [IStep]
      [IStep]  --(this file, machine: [ngx_conn_evidence])-->     [CNStep]
      [CNStep] --(PCNginxComp, machine)-->                          [NStep]

    - PC72 [IStep]: the connection as nginx's request code runs it, by
      phase: the request-line caller ([SpecLineCaller.LStar]), the
      header caller ([HStar]), then a chunked ([KStar]) or
      Content-Length ([LStarB]) body caller.  [recv()] appends to the
      buffer the current caller reads ([feed]); each parser call that
      waits, each buffer move or reuse, each partial body take is an
      internal step; a phase ends on its caller's return; the request is
      forwarded or refused on the caller's last return and the five
      local relations ([LocalContracts]); a full buffer closes ([SLimitLine],
      [SLimitHdr]); any close ([SClose]).  It is not [CNStep]: it has no
      [c_req], and its decisions read caller configurations, not the
      stream.  It is a hand-written model; the edge from the C code to it
      is not proved.
    - PC73 [pi], [Inv]: the projection keeps the client side and nginx's
      byte and request bookkeeping; the phase is dropped.  [Inv]: the
      buffer start is in the received bytes, the received bytes are
      bytes, and the active caller's history is the unconsumed stream
      ([PhInv]).
    - PC74 [conn_init] (N5), PC75–PC76 [conn_internal] (N6: waits,
      buffer moves, partial takes and phase changes leave the projection
      unchanged; the chunked wait, N8p, needs no [c_req] theorem here),
      PC77 [conn_obs] (N7: every labelled step is a [CNStep] step; the
      decisions go through [PCNgxFinal.caller_classify]), PC78
      [conn_envback] (N13: every committed request [Fwdable], and at most
      [MAXOFF - 9] bytes received over the whole connection, are closed
      backwards).
    - PC-F14 [limit_close_state], [close_state]: the implementation's close
      ends in the state [NLClose] gives, not only some state.
    - PC79 [ngx_conn_evidence], [ngx_conn_profile]: [Evidence] and,
      through [PCEvidNginx.ngx_impl_profile], conformance of [IStep] to
      the front-end profile on its environment.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecRequestLine SpecProcessLine SpecProcessLineMove SpecLineCaller SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller SpecPrhHeader.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace INVCore INVEvent PCCore PCChain PCComp PCEvid.
From FvHttp Require NgxReq.
From FvNgxBridge Require ReqLineStep BridgeHeaders CallerBody CallerHeader CallerCompose CallerHandoff ImplDecide ImplTarget HeaderLowcase ImplConn
  PCNginxComp PCEvidNginx PCNgxDecide PCNgxCover PCNgxFinal.
Import ListNotations.

Module RL := NginxFV.SpecRequestLine.
Module PL := NginxFV.SpecProcessLine.
Module MV := NginxFV.SpecProcessLineMove.
Module C := NginxFV.SpecHeader.
Module KC := NginxFV.SpecChunked.
Module P := NginxFV.SpecPrhHeader.
Module CL := NginxFV.SpecLineCaller.
Module HSC := NginxFV.SpecHeaderCaller.
Module BSC := NginxFV.SpecBodyCaller.
Module CH := FvNgxBridge.CallerHeader.
Module CC := FvNgxBridge.CallerCompose.
Module CHo := FvNgxBridge.CallerHandoff.
Module D := FvNgxBridge.ImplDecide.
Module T := FvNgxBridge.ImplTarget.
Module I := FvNgxBridge.ImplConn.
Module R := FvHttp.NgxReq.
Module NC := FvNgxBridge.PCNginxComp.
Module EN := FvNgxBridge.PCEvidNginx.
Module ND := FvNgxBridge.PCNgxDecide.
Module NV := FvNgxBridge.PCNgxCover.
Module NF := FvNgxBridge.PCNgxFinal.

Local Open Scope Z_scope.

(** ** Lists *)

Lemma skipn_suffix (p r : list Z) : skipn (length (p ++ r) - length r) (p ++ r) = r.
Proof. rewrite length_app. replace (length p + length r - length r)%nat with (length p) by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity. Qed.

Lemma zs_ok b : KC.bytes_ok (ReqLineStep.zs b).
Proof. unfold KC.bytes_ok, ReqLineStep.zs. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (c & <- & _). apply ReqLineStep.bz_range. Qed.

Lemma ok_app_r (a b : list Z) : KC.bytes_ok (a ++ b) -> KC.bytes_ok b.
Proof. unfold KC.bytes_ok. intros H. apply Forall_app in H. exact (proj2 H). Qed.

Lemma ok_app_l (a b : list Z) : KC.bytes_ok (a ++ b) -> KC.bytes_ok a.
Proof. unfold KC.bytes_ok. intros H. apply Forall_app in H. exact (proj1 H). Qed.

(** ** The streams of the handed-over callers *)

Lemma stream2_cw c1 k1 c2 M : HSC.HStar (CHo.head_start c1 k1) c2 ->
  exists z, NV.stream2 c1 c2 M = CL.c_w c1 ++ z.
Proof.
  intros S2. destruct (CHo.hstar_grow _ _ S2) as (rh & Eh). cbn [CHo.head_start HSC.h_w] in Eh.
  exists (rh ++ M). unfold NV.stream2. rewrite Eh, <- !app_assoc, (app_assoc (firstn _ _) (CL.cbuf c1)). unfold CL.cbuf.
  rewrite firstn_skipn. reflexivity.
Qed.

Lemma stream_body c1 c2 rb : CHo.stream c1 c2 (HSC.hbuf c2 ++ rb) [] = NV.stream2 c1 c2 rb.
Proof.
  unfold CHo.stream, NV.stream2, HSC.hbuf. rewrite app_nil_r. f_equal.
  rewrite app_assoc, firstn_skipn. reflexivity.
Qed.

Lemma stream2_head c1 k1 : NV.stream2 c1 (CHo.head_start c1 k1) [] = CL.c_w c1.
Proof. unfold NV.stream2, CHo.head_start, CL.cbuf. cbn [HSC.h_w]. rewrite app_nil_r. apply firstn_skipn. Qed.

(** [r->method] is the stream's, whatever follows the line. *)
Lemma method_stable w1 c1 z : CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = RL.NGX_OK ->
  RL.s_method (RL.r_st (RL.parse (CL.c_w c1 ++ z) 0 RL.fresh)) = RL.s_method (RL.r_st (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1))).
Proof.
  intros S1 Ok. assert (Na : RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) <> RL.NGX_AGAIN) by (rewrite Ok; discriminate).
  destruct (CC.line_c_req w1 c1 z S1 Na) as (_ & _ & _ & E4). cbv zeta in E4. rewrite E4. reflexivity.
Qed.

Section Conn.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> RL.st -> bool -> Prop.
  Variable HandR : list field -> option R.nix -> Prop.
  Variable PrhR : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> R.nix -> bool -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.

  Abbreviation LC := (ND.LocalContracts HostR HandR PrhR TgtR CloseR).

  (** ** PC72: the implementation *)

  (** [r->method], as the line caller's last call left it. *)
  Definition mth (c1 : CL.cfg) : Z := RL.s_method (RL.r_st (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1))).
  Definition lrc (c1 : CL.cfg) : Z := RL.r_rc (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)).
  Definition hcall (c2 : HSC.hcfg) : C.out := C.parse false false (HSC.hbuf c2) (HSC.h_pos c2) (HSC.h_m c2).

  Inductive phase :=
  | PLine (w1 : list Z) (c1 : CL.cfg)
  | PHdr (w1 : list Z) (c1 : CL.cfg) (k1 ver : Z) (c2 : HSC.hcfg)
  | PBodyK (w1 : list Z) (c1 : CL.cfg) (k1 ver : Z) (c2 : HSC.hcfg) (kh : Z) (st : R.nix) (o : P.prh_out) (c3 : BSC.kcfg)
  | PBodyL (w1 : list Z) (c1 : CL.cfg) (k1 ver : Z) (c2 : HSC.hcfg) (kh : Z) (st : R.nix) (o : P.prh_out) (c3 : BSC.lcfg)
  | PDead.

  Record ist := IS { i_k : I.kst; i_n : I.nst; i_ph : phase }.

  (** [recv()]: the bytes go to the buffer of the caller that reads. *)
  Definition feed (ph : phase) (B : list Z) : phase :=
    match ph with
    | PLine w1 c1 => PLine w1 (CL.Cfg (CL.c_w c1 ++ B) (CL.c_d c1) (CL.c_p0 c1) (CL.c_x c1) (CL.c_pos c1) (CL.c_m c1))
    | PHdr w1 c1 k1 ver c2 =>
        PHdr w1 c1 k1 ver (HSC.HC (HSC.h_w c2 ++ B) (HSC.h_d c2) (HSC.h_p0 c2) (HSC.h_pos c2) (HSC.h_m c2) (HSC.h_n c2) (HSC.h_fs c2))
    | PBodyK w1 c1 k1 ver c2 kh st o c3 =>
        PBodyK w1 c1 k1 ver c2 kh st o (BSC.KC (BSC.k_w c3 ++ B) (BSC.k_d c3) (BSC.k_p c3) (BSC.k_q c3) (BSC.k_sz c3) (BSC.k_out c3))
    | PBodyL w1 c1 k1 ver c2 kh st o c3 =>
        PBodyL w1 c1 k1 ver c2 kh st o (BSC.LC (BSC.l_w c3 ++ B) (BSC.l_d c3) (BSC.l_p c3) (BSC.l_rest c3) (BSC.l_out c3))
    | PDead => PDead
    end.

  Definition rbytes (k : I.kst) (n : I.nst) (d : nat) : list Z :=
    ReqLineStep.zs (firstn (d - length (I.n_in n)) (skipn (length (I.n_in n)) (I.cwire k))).

  Definition closen (n : I.nst) : I.nst := I.Nn (I.n_in n) (I.n_pos n) (I.n_reqs n) true (I.n_fq n) (I.n_out n).

  (** Commit [q], forward it with [ngx_http_proxy_create_request]'s
      bytes (IR06), keep [r] for the next request. *)
  Definition accn (n : I.nst) (q : D.creq) (r : list Z) (c : bool) : I.nst :=
    I.Nn (I.n_in n) (I.n_pos n + (length (I.cbuf n) - length r)) (I.n_reqs n ++ [q]) c (I.n_fq n ++ [q])
      (I.n_out n ++ I.cwrite_k hostv (T.set_t q (T.c_uri (I.cbuf n))) (HeaderLowcase.c_keys (I.cbuf n))).

  Definition nextph (r : list Z) (c : bool) : phase := if c then PDead else PLine r (CL.Cfg r 0 0 RL.PNull 0 RL.fresh).

  (** The request fields read from [r->request_start], [r->method_end]
      and the Host check, at the decision. *)
  Definition HostAt (s : list Z) (a e : Z) : Prop :=
    RL.s_rs (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt a /\ RL.s_me (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt e /\
    HostR s (RL.r_st (RL.parse s 0 RL.fresh)) true.

  Definition accq (s : list Z) (a e : Z) (t : list Z) (ver : Z) (fs : list (list Z * list Z)) (b : list Z) : D.creq :=
    D.CReq (D.zsl s a (e + 1)) t ver fs b.

  Inductive iev := EWrite (w : qwrite) | EAbort (w : qwrite) (j : nat) | ENet (d : nat) | ERecv (d : nat)
    | ESilent | EAcc (q : D.creq) (c : bool) | ERej | EClose | ELimit.

  Definition lab (e : iev) : option (option nev) :=
    match e with
    | EWrite w => Some (Some (NWrite w)) | EAbort w j => Some (Some (NAbort w j)) | ENet _ => Some None
    | ERecv d => Some (Some (NDlv d)) | ESilent => None | EAcc q c => Some (Some (NFwd (D.areq q) c))
    | ERej => Some (Some (NMid true)) | EClose | ELimit => Some (Some NClose)
    end.

  Inductive IStep : ist -> iev -> ist -> Prop :=
  (* the client and the kernel *)
  | SWrite fw0 tl net n ph w : qw_ok w ->
      IStep (IS (I.K fw0 tl false net) n ph) (EWrite w) (IS (I.K (fw0 ++ [w]) tl false net) n ph)
  | SAbort fw0 tl net n ph w j : qw_ok w -> (j < length (qw_bytes w))%nat ->
      IStep (IS (I.K fw0 tl false net) n ph) (EAbort w j) (IS (I.K fw0 (firstn j (qw_bytes w)) true net) n ph)
  | SNet k n ph d : (I.k_net k <= d)%nat -> (d <= length (I.cwire k))%nat ->
      IStep (IS k n ph) (ENet d) (IS (I.K (I.k_fwd k) (I.k_tail k) (I.k_fclosed k) d) n ph)
  (* recv() into the buffer the current caller reads *)
  | SRecv k n ph d : I.n_closed n = false -> (length (I.n_in n) <= d)%nat -> (d <= I.k_net k)%nat ->
      IStep (IS k n ph) (ERecv d)
        (IS k (I.Nn (I.n_in n ++ rbytes k n d) (I.n_pos n) (I.n_reqs n) false (I.n_fq n) (I.n_out n)) (feed ph (rbytes k n d)))
  (* the callers' own steps: calls that wait, buffer moves and reuse, body takes *)
  | SLine k n w1 c1 c1' : CL.LStep c1 c1' -> CL.c_w c1' = CL.c_w c1 ->
      IStep (IS k n (PLine w1 c1)) ESilent (IS k n (PLine w1 c1'))
  | SHdr k n w1 c1 k1 ver c2 c2' : HSC.HStep c2 c2' -> HSC.h_w c2' = HSC.h_w c2 ->
      IStep (IS k n (PHdr w1 c1 k1 ver c2)) ESilent (IS k n (PHdr w1 c1 k1 ver c2'))
  | SBodyK k n w1 c1 k1 ver c2 kh st o c3 c3' : BSC.KStep c3 c3' -> BSC.k_w c3' = BSC.k_w c3 ->
      IStep (IS k n (PBodyK w1 c1 k1 ver c2 kh st o c3)) ESilent (IS k n (PBodyK w1 c1 k1 ver c2 kh st o c3'))
  | SBodyL k n w1 c1 k1 ver c2 kh st o c3 c3' : BSC.LStep c3 c3' -> BSC.l_w c3' = BSC.l_w c3 ->
      IStep (IS k n (PBodyL w1 c1 k1 ver c2 kh st o c3)) ESilent (IS k n (PBodyL w1 c1 k1 ver c2 kh st o c3'))
  (* a caller returns and hands over *)
  | SLineDone k n w1 c1 k1 ver : lrc c1 = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> 1000 <= ver ->
      IStep (IS k n (PLine w1 c1)) ESilent (IS k n (PHdr w1 c1 k1 ver (CHo.head_start c1 k1)))
  | SHdrDoneK k n w1 c1 k1 ver c2 kh m1 st o : hcall c2 = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) -> PrhR (D.c_prh_in (mth c1) ver st) o ->
      P.out_ret o = P.NGX_OK -> P.out_chunked o = 1 ->
      IStep (IS k n (PHdr w1 c1 k1 ver c2)) ESilent
        (IS k n (PBodyK w1 c1 k1 ver c2 kh st o (BSC.KC (HSC.hbuf c2) 0 (kh + 1) KC.CStart 0 [])))
  | SHdrDoneL k n w1 c1 k1 ver c2 kh m1 st o : hcall c2 = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) -> PrhR (D.c_prh_in (mth c1) ver st) o ->
      P.out_ret o = P.NGX_OK -> P.out_chunked o <> 1 -> 0 <= P.out_content_length_n o ->
      IStep (IS k n (PHdr w1 c1 k1 ver c2)) ESilent
        (IS k n (PBodyL w1 c1 k1 ver c2 kh st o (BSC.LC (HSC.hbuf c2) 0 (kh + 1) (P.out_content_length_n o) [])))
  (* refusals: ngx_http_finalize_request with an error, the connection closed *)
  | SRejLine k n w1 c1 : I.n_closed n = false -> lrc c1 <> RL.NGX_AGAIN -> lrc c1 <> RL.NGX_OK ->
      IStep (IS k n (PLine w1 c1)) ERej (IS k (closen n) PDead)
  | SRejHost k n w1 c1 k1 ver a e : I.n_closed n = false -> lrc c1 = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver ->
      RL.s_rs (RL.r_st (RL.parse (I.cbuf n) 0 RL.fresh)) = RL.PAt a -> RL.s_me (RL.r_st (RL.parse (I.cbuf n) 0 RL.fresh)) = RL.PAt e ->
      HostR (I.cbuf n) (RL.r_st (RL.parse (I.cbuf n) 0 RL.fresh)) false ->
      IStep (IS k n (PLine w1 c1)) ERej (IS k (closen n) PDead)
  | SRejHdr k n w1 c1 k1 ver c2 a e m1 : I.n_closed n = false -> HostAt (I.cbuf n) a e -> hcall c2 = C.OInval m1 ->
      IStep (IS k n (PHdr w1 c1 k1 ver c2)) ERej (IS k (closen n) PDead)
  | SRejHand k n w1 c1 k1 ver c2 a e kh m1 : I.n_closed n = false -> HostAt (I.cbuf n) a e -> hcall c2 = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) None ->
      IStep (IS k n (PHdr w1 c1 k1 ver c2)) ERej (IS k (closen n) PDead)
  | SRejPrh k n w1 c1 k1 ver c2 a e kh m1 st o : I.n_closed n = false -> HostAt (I.cbuf n) a e -> hcall c2 = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) -> PrhR (D.c_prh_in (mth c1) ver st) o -> P.out_ret o <> P.NGX_OK ->
      IStep (IS k n (PHdr w1 c1 k1 ver c2)) ERej (IS k (closen n) PDead)
  | SRejBody k n w1 c1 k1 ver c2 kh st o c3 a e sz1 : I.n_closed n = false -> HostAt (I.cbuf n) a e -> BSC.kcall c3 = KC.OInval sz1 ->
      IStep (IS k n (PBodyK w1 c1 k1 ver c2 kh st o c3)) ERej (IS k (closen n) PDead)
  (* forwards *)
  | SAcc09 k n w1 c1 k1 ver a e t : I.n_closed n = false -> lrc c1 = RL.NGX_OK ->
      RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 ->
      RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver -> ver < 1000 ->
      HostAt (I.cbuf n) a e -> TgtR (I.cbuf n) t ->
      IStep (IS k n (PLine w1 c1)) (EAcc (accq (I.cbuf n) a e t ver [] []) true)
        (IS k (accn n (accq (I.cbuf n) a e t ver [] []) (skipn (Z.to_nat (k1 + CL.c_d c1)) (I.cbuf n)) true) PDead)
  | SAccNone k n w1 c1 k1 ver c2 a e t cl0 kh m1 st o : I.n_closed n = false -> HostAt (I.cbuf n) a e -> hcall c2 = C.OHDone kh m1 ->
      HandR (map D.bpair (HSC.h_fs c2)) (Some st) -> PrhR (D.c_prh_in (mth c1) ver st) o -> P.out_ret o = P.NGX_OK ->
      P.out_chunked o <> 1 -> P.out_content_length_n o < 0 -> TgtR (I.cbuf n) t -> CloseR (D.vdec ver) st cl0 ->
      let q := accq (I.cbuf n) a e t ver (HSC.h_fs c2) [] in
      let r := skipn (Z.to_nat (kh + 1)) (HSC.hbuf c2 ++ []) in
      let c := cl0 || early (D.bs (D.zsl (I.cbuf n) a (e + 1))) (D.bs t) in
      IStep (IS k n (PHdr w1 c1 k1 ver c2)) (EAcc q c) (IS k (accn n q r c) (nextph r c))
  | SAccK k n w1 c1 k1 ver c2 kh st o c3 a e t cl0 kb sz1 : I.n_closed n = false -> HostAt (I.cbuf n) a e ->
      BSC.kcall c3 = KC.ODone kb sz1 -> TgtR (I.cbuf n) t -> CloseR (D.vdec ver) st cl0 ->
      let q := accq (I.cbuf n) a e t ver (HSC.h_fs c2) (BSC.k_out c3) in
      let r := skipn (Z.to_nat (BSC.k_d c3 + kb + 1)) (BSC.k_w c3 ++ []) in
      let c := cl0 || early (D.bs (D.zsl (I.cbuf n) a (e + 1))) (D.bs t) in
      IStep (IS k n (PBodyK w1 c1 k1 ver c2 kh st o c3)) (EAcc q c) (IS k (accn n q r c) (nextph r c))
  | SAccL k n w1 c1 k1 ver c2 kh st o c3 a e t cl0 : I.n_closed n = false -> HostAt (I.cbuf n) a e ->
      BSC.l_rest c3 = 0 -> TgtR (I.cbuf n) t -> CloseR (D.vdec ver) st cl0 ->
      let q := accq (I.cbuf n) a e t ver (HSC.h_fs c2) (BSC.l_out c3) in
      let r := skipn (Z.to_nat (BSC.l_d c3 + BSC.l_p c3)) (BSC.l_w c3 ++ []) in
      let c := cl0 || early (D.bs (D.zsl (I.cbuf n) a (e + 1))) (D.bs t) in
      IStep (IS k n (PBodyL w1 c1 k1 ver c2 kh st o c3)) (EAcc q c) (IS k (accn n q r c) (nextph r c))
  (* large_client_header_buffers exhausted: 414 or 494, then close *)
  | SLimitLine k n w1 c1 : lrc c1 = RL.NGX_AGAIN -> full (CL.cbuf c1) = true ->
      IStep (IS k n (PLine w1 c1)) ELimit (IS k (closen n) PDead)
  | SLimitHdr k n w1 c1 k1 ver c2 m1 : hcall c2 = C.OAgain m1 -> full (HSC.hbuf c2) = true ->
      IStep (IS k n (PHdr w1 c1 k1 ver c2)) ELimit (IS k (closen n) PDead)
  (* the client closes, a timeout, a close after the response *)
  | SClose k n ph : IStep (IS k n ph) EClose (IS k (closen n) PDead).

  Definition IInit (i : ist) : Prop := i = IS (I.ck I.cinit) (I.cn I.cinit) (PLine [] (CL.Cfg [] 0 0 RL.PNull 0 RL.fresh)).

  (** ** PC73: projection and invariant *)
  Definition pi (i : ist) : I.kst * I.nst := (i_k i, i_n i).

  Definition LineOk (w1 : list Z) (c1 : CL.cfg) (k1 ver : Z) : Prop :=
    CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 /\ lrc c1 = RL.NGX_OK /\
    RL.r_pos (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some k1 /\
    RL.r_version (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) = Some ver /\ 1000 <= ver.

  Definition HeadIn (c1 : CL.cfg) (ver : Z) (c2 : HSC.hcfg) (kh : Z) (st : R.nix) (o : P.prh_out) : Prop :=
    (exists m1, hcall c2 = C.OHDone kh m1) /\ HandR (map D.bpair (HSC.h_fs c2)) (Some st) /\
    PrhR (D.c_prh_in (mth c1) ver st) o /\ P.out_ret o = P.NGX_OK.

  Definition PhInv (s : list Z) (ph : phase) : Prop :=
    match ph with
    | PLine w1 c1 => CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 /\ CL.c_w c1 = s
    | PHdr w1 c1 k1 ver c2 => LineOk w1 c1 k1 ver /\ HSC.HStar (CHo.head_start c1 k1) c2 /\ s = NV.stream2 c1 c2 []
    | PBodyK w1 c1 k1 ver c2 kh st o c3 => LineOk w1 c1 k1 ver /\ HSC.HStar (CHo.head_start c1 k1) c2 /\
        HeadIn c1 ver c2 kh st o /\ P.out_chunked o = 1 /\ KC.bytes_ok (HSC.hbuf c2) /\
        BSC.KStar (BSC.KC (HSC.hbuf c2) 0 (kh + 1) KC.CStart 0 []) c3 /\ s = CHo.stream c1 c2 (BSC.k_w c3) []
    | PBodyL w1 c1 k1 ver c2 kh st o c3 => LineOk w1 c1 k1 ver /\ HSC.HStar (CHo.head_start c1 k1) c2 /\
        HeadIn c1 ver c2 kh st o /\ P.out_chunked o <> 1 /\ 0 <= P.out_content_length_n o /\
        BSC.LStarB (BSC.LC (HSC.hbuf c2) 0 (kh + 1) (P.out_content_length_n o) []) c3 /\ s = CHo.stream c1 c2 (BSC.l_w c3) []
    | PDead => True
    end.

  Definition Inv (i : ist) : Prop :=
    (I.n_pos (i_n i) <= length (I.n_in (i_n i)))%nat /\ KC.bytes_ok (I.n_in (i_n i)) /\ PhInv (I.cbuf (i_n i)) (i_ph i).

  (** PC78: the environment: committed requests are [Fwdable], and the
      connection receives at most [MAXOFF - 9] bytes in total ([n_in]
      is everything [recv()] returned since the connection opened, over
      every keep-alive request, not one request or one buffer; the bound
      is the chunked parser's [off_t] bound, PC-F16). *)
  Definition Env (i : ist) : Prop :=
    NC.AllFwdableN hostv (pi i) /\ Z.of_nat (length (I.n_in (i_n i))) <= KC.MAXOFF - 9.

  (** ** PC74 (N5) *)
  Theorem conn_init : InitCorr ist (I.kst * I.nst) IInit (NC.CNInit) pi Inv.
  Proof.
    intros i Ii. unfold IInit in Ii. subst i. split; [reflexivity|].
    unfold Inv, PhInv. cbn. split; [lia|]. split; [constructor|]. split; [apply CL.LS0|reflexivity].
  Qed.

  (** ** PC75, PC76 (N6, N8p): internal steps *)
  Theorem conn_internal : InternalPres ist iev (I.kst * I.nst) (option nev) IStep lab pi Inv Env.
  Proof.
    intros i e i' (Hp & Hb & Ph) St _ Lb. destruct St; cbn in Lb; try discriminate Lb; split; try reflexivity;
      unfold Inv in *; cbn [i_n i_ph] in *; (split; [exact Hp|]); (split; [exact Hb|]); cbn [PhInv] in *.
    - destruct Ph as (S1 & Ew). split; [exact (CL.lstar_trans _ _ _ S1 (CL.LS1 _ _ _ H (CL.LS0 _)))|congruence].
    - destruct Ph as (Lo & S2 & Es). split; [exact Lo|]. split; [exact (HSC.hstar_trans _ _ _ S2 (HSC.hstar_one _ _ H))|].
      rewrite Es. unfold NV.stream2. rewrite H0. reflexivity.
    - destruct Ph as (Lo & S2 & Hi & Ch & Bo & S3 & Es). do 5 (split; [assumption|]).
      split; [exact (BSC.kstar_trans _ _ _ S3 (BSC.kstar_one _ _ H))|]. rewrite Es, H0. reflexivity.
    - destruct Ph as (Lo & S2 & Hi & Ch & Hn & S3 & Es). do 5 (split; [assumption|]).
      split; [exact (BSC.lstarb_trans _ _ _ S3 (BSC.LB1 _ _ _ H (BSC.LB0 _)))|]. rewrite Es, H0. reflexivity.
    - destruct Ph as (S1 & Ew). split; [repeat split; assumption|]. split; [apply HSC.HS0|].
      rewrite stream2_head. symmetry. exact Ew.
    - destruct Ph as (Lo & S2 & Es). split; [exact Lo|]. split; [exact S2|]. split; [repeat split; eauto|].
      split; [exact H3|]. split.
      + pose proof (KC.bytes_ok_skipn (I.n_pos n) _ Hb) as Hc. change (KC.bytes_ok (I.cbuf n)) in Hc.
        rewrite Es in Hc. unfold NV.stream2 in Hc. unfold HSC.hbuf. apply KC.bytes_ok_skipn.
        apply ok_app_r in Hc. rewrite app_nil_r in Hc. exact Hc.
      + split; [apply BSC.KS0|]. cbn [BSC.k_w]. rewrite Es, <- (app_nil_r (HSC.hbuf c2)), stream_body. reflexivity.
    - destruct Ph as (Lo & S2 & Es). split; [exact Lo|]. split; [exact S2|]. split; [repeat split; eauto|].
      split; [exact H3|]. split; [exact H4|].
      split; [apply BSC.LB0|]. cbn [BSC.l_w]. rewrite Es, <- (app_nil_r (HSC.hbuf c2)), stream_body. reflexivity.
  Qed.

  (** ** PC77 (N7): labelled steps *)

  Hypothesis L : LC.

  Lemma cls s d y : NF.CallerDec2 early HostR HandR PrhR TgtR CloseR full s d -> NF.wout d = Some y -> y = D.c_req early s.
  Proof. intros H Eo. exact (proj1 (NF.caller_classify early HostR HandR PrhR TgtR CloseR full s d L H) y Eo). Qed.

  Lemma mth_s w1 c1 k1 ver c2 M s : LineOk w1 c1 k1 ver -> HSC.HStar (CHo.head_start c1 k1) c2 -> s = NV.stream2 c1 c2 M ->
    RL.s_method (RL.r_st (RL.parse s 0 RL.fresh)) = mth c1.
  Proof.
    intros (S1 & Ok & _) S2 Es. destruct (stream2_cw c1 k1 c2 M S2) as (z & Ez). subst s. rewrite Ez.
    exact (method_stable w1 c1 z S1 Ok).
  Qed.

  Lemma linehost w1 c1 k1 ver c2 M s a e : LineOk w1 c1 k1 ver -> HSC.HStar (CHo.head_start c1 k1) c2 ->
    s = NV.stream2 c1 c2 M -> HostAt s a e -> NV.LineHost HostR s c1 k1 ver c2 M.
  Proof.
    intros (S1 & Ok & Pk & Vr & Hv) S2 Es (Ra & Me & Ho).
    split; [exists w1; exact S1|]. do 4 (split; [assumption|]). split; [exact S2|]. split; [exact Es|].
    split; [exists a, e; split; assumption|exact Ho].
  Qed.

  Lemma headok w1 c1 k1 ver c2 M s a e kh st o : LineOk w1 c1 k1 ver -> HSC.HStar (CHo.head_start c1 k1) c2 ->
    s = NV.stream2 c1 c2 M -> HostAt s a e -> HeadIn c1 ver c2 kh st o -> NF.HeadOk HostR HandR PrhR s c1 k1 ver c2 M kh o.
  Proof.
    intros Lo S2 Es Ha ((m1 & Dn) & Hd & Po & Ro). split; [exact (linehost w1 c1 k1 ver c2 M s a e Lo S2 Es Ha)|].
    split; [exists m1; exact Dn|]. split; [|exact Ro]. exists st. split; [exact Hd|].
    rewrite (mth_s w1 c1 k1 ver c2 M s Lo S2 Es). exact Po.
  Qed.

  Lemma cbuf_recv n B : (I.n_pos n <= length (I.n_in n))%nat ->
    I.cbuf (I.Nn (I.n_in n ++ B) (I.n_pos n) (I.n_reqs n) false (I.n_fq n) (I.n_out n)) = I.cbuf n ++ B.
  Proof.
    intros H. unfold I.cbuf. cbn [I.n_in I.n_pos]. rewrite skipn_app.
    replace (I.n_pos n - length (I.n_in n))%nat with 0%nat by lia. reflexivity.
  Qed.

  Lemma acc_inv k n q r c p : (I.n_pos n <= length (I.n_in n))%nat -> KC.bytes_ok (I.n_in n) -> I.cbuf n = p ++ r ->
    Inv (IS k (accn n q r c) (nextph r c)).
  Proof.
    intros Hp Hb Ec. unfold Inv, accn. cbn [i_n i_ph I.n_in I.n_pos].
    assert (Lc : length (I.cbuf n) = (length (I.n_in n) - I.n_pos n)%nat) by (unfold I.cbuf; apply length_skipn).
    assert (Lr : (length r <= length (I.cbuf n))%nat) by (rewrite Ec, length_app; lia).
    split; [lia|]. split; [exact Hb|].
    assert (Eb : I.cbuf (I.Nn (I.n_in n) (I.n_pos n + (length (I.cbuf n) - length r)) (I.n_reqs n ++ [q]) c (I.n_fq n ++ [q])
              (I.n_out n ++ I.cwrite_k hostv (T.set_t q (T.c_uri (I.cbuf n))) (HeaderLowcase.c_keys (I.cbuf n)))) = r).
    { unfold I.cbuf at 1. cbn [I.n_in I.n_pos].
      replace (I.n_pos n + (length (I.cbuf n) - length r))%nat with ((length (I.cbuf n) - length r) + I.n_pos n)%nat by lia.
      rewrite <- skipn_skipn. change (skipn (I.n_pos n) (I.n_in n)) with (I.cbuf n). rewrite Ec. apply skipn_suffix. }
    rewrite Eb. destruct c; cbn; [exact I|]. split; [apply CL.LS0|reflexivity].
  Qed.

  Lemma close_inv k n : Inv (IS k n PDead) -> Inv (IS k (closen n) PDead).
  Proof. intros (Hp & Hb & _). split; [exact Hp|]. split; [exact Hb|exact I]. Qed.

  Lemma kw_bound c1 c2 c3 n : Z.of_nat (length (I.n_in n)) <= KC.MAXOFF - 9 -> I.cbuf n = CHo.stream c1 c2 (BSC.k_w c3) [] ->
    PL.blen (BSC.k_w c3 ++ []) <= KC.MAXOFF - 9.
  Proof.
    intros Hm Ec. assert (Lc : (length (I.cbuf n) <= length (I.n_in n))%nat) by (unfold I.cbuf; rewrite length_skipn; lia).
    rewrite Ec in Lc. unfold CHo.stream in Lc. rewrite !length_app in Lc. unfold PL.blen. rewrite app_nil_r. lia.
  Qed.

  Theorem conn_obs : ObsStepSim ist iev (I.kst * I.nst) (option nev) IStep lab (NC.CNStep early hostv) pi Inv Env.
  Proof.
    intros i e i' v Iv St Ev Lb. pose proof Iv as (Hp & Hb & Ph).
    destruct St; cbn [lab] in Lb; try discriminate Lb; injection Lb as <-; unfold pi in *; cbn [i_k i_n i_ph PhInv] in *.
    - split; [apply NC.NLWrite; assumption|exact Iv].
    - split; [apply NC.NLAbort; assumption|exact Iv].
    - split; [apply NC.NLNet; assumption|exact Iv].
    - (* recv *)
      split; [apply NC.NLRecv; assumption|].
      unfold Inv. cbn [i_n i_ph I.n_in I.n_pos]. rewrite length_app. split; [lia|].
      split; [apply FvNgxBridge.CallerBody.bytes_app; [exact Hb|apply zs_ok]|].
      rewrite (cbuf_recv n _ Hp). destruct ph as [w1 c1|w1 c1 k1 ver c2|w1 c1 k1 ver c2 kh st o c3|w1 c1 k1 ver c2 kh st o c3|];
        cbn [feed PhInv] in *.
      + destruct Ph as (S1 & Ew). split; [exact (CL.lstar_trans _ _ _ S1 (CL.LS1 _ _ _ (CL.LRead c1 _) (CL.LS0 _)))|].
        cbn [CL.c_w]. rewrite Ew. reflexivity.
      + destruct Ph as (Lo & S2 & Es). split; [exact Lo|]. split; [exact (HSC.hstar_trans _ _ _ S2 (HSC.hstar_one _ _ (HSC.HRead c2 _)))|].
        rewrite Es. unfold NV.stream2. cbn [HSC.h_w]. rewrite !app_nil_r, app_assoc. reflexivity.
      + destruct Ph as (Lo & S2 & Hi & Ch & Bo & S3 & Es). do 5 (split; [assumption|]).
        split; [exact (BSC.kstar_trans _ _ _ S3 (BSC.kstar_one _ _ (BSC.KRead c3 _ (zs_ok _))))|].
        rewrite Es. unfold CHo.stream. cbn [BSC.k_w]. rewrite !app_nil_r, !app_assoc. reflexivity.
      + destruct Ph as (Lo & S2 & Hi & Ch & Hn & S3 & Es). do 5 (split; [assumption|]).
        split; [exact (BSC.lstarb_trans _ _ _ S3 (BSC.LB1 _ _ _ (BSC.LRead c3 _) (BSC.LB0 _)))|].
        rewrite Es. unfold CHo.stream. cbn [BSC.l_w]. rewrite !app_nil_r, !app_assoc. reflexivity.
      + exact I.
    - (* SRejLine *)
      destruct Ph as (S1 & Ew). split; [|exact (close_inv k n (conj Hp (conj Hb I)))].
      apply NC.NLReject; [assumption|]. symmetry. apply (cls _ (NF.WRej NV.RLine)); [|reflexivity].
      apply (NF.CRejLine' early HostR HandR PrhR TgtR CloseR full _ w1 c1 []); try assumption. rewrite app_nil_r. auto.
    - (* SRejHost *)
      destruct Ph as (S1 & Ew). split; [|exact (close_inv k n (conj Hp (conj Hb I)))].
      apply NC.NLReject; [assumption|]. symmetry. apply (cls _ (NF.WRej NV.RHost)); [|reflexivity].
      apply (NF.CRejHost' early HostR HandR PrhR TgtR CloseR full _ w1 c1 [] k1 ver a e); try assumption. rewrite app_nil_r. auto.
    - (* SRejHdr *)
      destruct Ph as (Lo & S2 & Es). split; [|exact (close_inv k n (conj Hp (conj Hb I)))].
      apply NC.NLReject; [assumption|]. symmetry. apply (cls _ (NF.WRej NV.RHdr)); [|reflexivity].
      exact (NF.CRejHdr' early HostR HandR PrhR TgtR CloseR full _ c1 k1 ver c2 [] m1 (linehost w1 c1 k1 ver c2 [] _ a e Lo S2 Es H0) H1).
    - (* SRejHand *)
      destruct Ph as (Lo & S2 & Es). split; [|exact (close_inv k n (conj Hp (conj Hb I)))].
      apply NC.NLReject; [assumption|]. symmetry. apply (cls _ (NF.WRej NV.RHand)); [|reflexivity].
      exact (NF.CRejHand' early HostR HandR PrhR TgtR CloseR full _ c1 k1 ver c2 [] kh m1 (linehost w1 c1 k1 ver c2 [] _ a e Lo S2 Es H0) H1 H2).
    - (* SRejPrh *)
      destruct Ph as (Lo & S2 & Es). split; [|exact (close_inv k n (conj Hp (conj Hb I)))].
      apply NC.NLReject; [assumption|]. symmetry. apply (cls _ (NF.WRej NV.RPrh)); [|reflexivity].
      apply (NF.CRejPrh' early HostR HandR PrhR TgtR CloseR full _ c1 k1 ver c2 [] kh m1 st o
        (linehost w1 c1 k1 ver c2 [] _ a e Lo S2 Es H0) H1 H2); [|exact H4].
      rewrite (mth_s w1 c1 k1 ver c2 [] _ Lo S2 Es). exact H3.
    - (* SRejBody *)
      destruct Ph as (Lo & S2 & Hi & Ch & Bo & S3 & Es). split; [|exact (close_inv k n (conj Hp (conj Hb I)))].
      apply NC.NLReject; [assumption|]. symmetry. apply (cls _ (NF.WRej NV.RBody)); [|reflexivity].
      destruct (CHo.kstar_grow _ _ S3) as (rb & Ek). cbn [BSC.k_w] in Ek.
      assert (Es' : I.cbuf n = NV.stream2 c1 c2 rb) by (rewrite Es, Ek; apply stream_body).
      apply (NF.CRejBody' early HostR HandR PrhR TgtR CloseR full _ c1 k1 ver c2 rb kh o c3 sz1 []
        (headok w1 c1 k1 ver c2 rb _ a e kh st o Lo S2 Es' H0 Hi) Ch Bo S3 H1).
      + rewrite app_nil_r. symmetry. exact Ek.
      + constructor.
      + exact (kw_bound c1 c2 c3 n (proj2 Ev) Es).
    - (* SAcc09 *)
      destruct Ph as (S1 & Ew). destruct H4 as (Ra & Me & Ho). split.
      + apply NC.NLAccept; [assumption|]. symmetry.
        apply (cls _ (NF.WAcc (accq (I.cbuf n) a e t ver [] []) (skipn (Z.to_nat (k1 + CL.c_d c1)) (I.cbuf n)) true)); [|reflexivity].
        apply (NF.CAcc09' early HostR HandR PrhR TgtR CloseR full _ w1 c1 [] k1 ver a e t); try assumption. rewrite app_nil_r. auto.
      + apply (acc_inv k n _ _ true (firstn (Z.to_nat (k1 + CL.c_d c1)) (I.cbuf n)) Hp Hb). symmetry. apply firstn_skipn.
    - (* SAccNone *)
      destruct Ph as (Lo & S2 & Es). pose proof Lo as (S1 & Ok & Pk & Vr & Hv). pose proof H0 as (Ra & Me & Ho).
      assert (Es' : I.cbuf n = CHo.stream c1 c2 (HSC.hbuf c2) []) by (rewrite Es, <- (app_nil_r (HSC.hbuf c2)), stream_body; reflexivity).
      split.
      + apply NC.NLAccept; [assumption|]. symmetry.
        apply (cls _ (NF.WAcc q r c)); [|reflexivity].
        apply (NF.CAcc11' early HostR HandR PrhR TgtR CloseR full _ w1 c1 k1 ver a e c2 kh m1 st (HSC.hbuf c2) [] (kh + 1) [] t cl0 o
          S1 Ok Pk Vr Hv S2 H1 Es' Ra Me Ho H2); try assumption.
        * rewrite (mth_s w1 c1 k1 ver c2 [] _ Lo S2 Es). exact H3.
        * apply CHo.BANone; assumption.
        * intros X. contradiction.
      + apply (acc_inv k n q r c (firstn (Z.to_nat (CL.c_d c1)) (CL.c_w c1) ++ firstn (Z.to_nat (HSC.h_d c2)) (HSC.h_w c2) ++
          firstn (Z.to_nat (kh + 1)) (HSC.hbuf c2 ++ [])) Hp Hb).
        rewrite Es'. unfold CHo.stream, r. rewrite <- !app_assoc, firstn_skipn. reflexivity.
    - (* SAccK *)
      destruct Ph as (Lo & S2 & ((m1 & Dn) & Hd & Po & Ro) & Ch & Bo & S3 & Es).
      pose proof Lo as (S1 & Ok & Pk & Vr & Hv). pose proof H0 as (Ra & Me & Ho).
      split.
      + apply NC.NLAccept; [assumption|]. symmetry.
        apply (cls _ (NF.WAcc q r c)); [|reflexivity].
        assert (Ew : I.cbuf n = NV.stream2 c1 c2 (skipn (length (HSC.hbuf c2)) (BSC.k_w c3))).
        { destruct (CHo.kstar_grow _ _ S3) as (rb & Ek). cbn [BSC.k_w] in Ek. rewrite Es, Ek, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
          apply stream_body. }
        apply (NF.CAcc11' early HostR HandR PrhR TgtR CloseR full _ w1 c1 k1 ver a e c2 kh m1 st (BSC.k_w c3) (BSC.k_out c3)
          (BSC.k_d c3 + kb + 1) [] t cl0 o S1 Ok Pk Vr Hv S2 Dn Es Ra Me Ho Hd); try assumption.
        * rewrite (mth_s w1 c1 k1 ver c2 _ _ Lo S2 Ew). exact Po.
        * exact (CHo.BAChunked o (HSC.hbuf c2) (kh + 1) c3 kb sz1 Ch Bo S3 H1).
        * intros _. split; [constructor|exact (kw_bound c1 c2 c3 n (proj2 Ev) Es)].
      + apply (acc_inv k n q r c (firstn (Z.to_nat (CL.c_d c1)) (CL.c_w c1) ++ firstn (Z.to_nat (HSC.h_d c2)) (HSC.h_w c2) ++
          firstn (Z.to_nat (BSC.k_d c3 + kb + 1)) (BSC.k_w c3 ++ [])) Hp Hb).
        rewrite Es. unfold CHo.stream, r. rewrite <- !app_assoc, firstn_skipn. reflexivity.
    - (* SAccL *)
      destruct Ph as (Lo & S2 & ((m1 & Dn) & Hd & Po & Ro) & Ch & Hn & S3 & Es).
      pose proof Lo as (S1 & Ok & Pk & Vr & Hv). pose proof H0 as (Ra & Me & Ho).
      split.
      + apply NC.NLAccept; [assumption|]. symmetry.
        apply (cls _ (NF.WAcc q r c)); [|reflexivity].
        assert (Ew : I.cbuf n = NV.stream2 c1 c2 (skipn (length (HSC.hbuf c2)) (BSC.l_w c3))).
        { destruct (CHo.lstarb_grow _ _ S3) as (rb & Ek). cbn [BSC.l_w] in Ek. rewrite Es, Ek, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
          apply stream_body. }
        apply (NF.CAcc11' early HostR HandR PrhR TgtR CloseR full _ w1 c1 k1 ver a e c2 kh m1 st (BSC.l_w c3) (BSC.l_out c3)
          (BSC.l_d c3 + BSC.l_p c3) [] t cl0 o S1 Ok Pk Vr Hv S2 Dn Es Ra Me Ho Hd); try assumption.
        * rewrite (mth_s w1 c1 k1 ver c2 _ _ Lo S2 Ew). exact Po.
        * exact (CHo.BALength o (HSC.hbuf c2) (kh + 1) c3 Ch Hn S3 H1).
        * intros X. contradiction.
      + apply (acc_inv k n q r c (firstn (Z.to_nat (CL.c_d c1)) (CL.c_w c1) ++ firstn (Z.to_nat (HSC.h_d c2)) (HSC.h_w c2) ++
          firstn (Z.to_nat (BSC.l_d c3 + BSC.l_p c3)) (BSC.l_w c3 ++ [])) Hp Hb).
        rewrite Es. unfold CHo.stream, r. rewrite <- !app_assoc, firstn_skipn. reflexivity.
    - split; [apply NC.NLClose|exact (close_inv k n (conj Hp (conj Hb I)))].
    - split; [apply NC.NLClose|exact (close_inv k n (conj Hp (conj Hb I)))].
    - split; [apply NC.NLClose|exact (close_inv k n (conj Hp (conj Hb I)))].
  Qed.

  (** ** PC-F14: the close ends where [NLClose] ends *)
  Theorem close_state k n ph i' e : IStep (IS k n ph) e i' -> (e = EClose \/ e = ELimit) ->
    pi i' = (k, I.Nn (I.n_in n) (I.n_pos n) (I.n_reqs n) true (I.n_fq n) (I.n_out n)) /\
    NC.CNStep early hostv (k, n) (Some NClose) (pi i').
  Proof.
    intros St He. inversion St; subst; destruct He as [He|He]; try discriminate He;
      (split; [reflexivity|apply NC.NLClose]).
  Qed.

  (** ** PC78 (N13) *)
  Theorem conn_envback : EnvBack ist iev IStep Env.
  Proof.
    intros i e i' St (Fa & Hm). unfold Env, pi, NC.AllFwdableN in *.
    destruct St; cbn [i_n i_k snd I.n_in I.n_reqs] in *; try (split; [exact Fa|exact Hm]);
      try (split; [intros q0 Hq; apply Fa; exact Hq|]); unfold accn, closen in *; cbn [I.n_reqs I.n_in] in *;
      try exact Hm; try (split; [intros q0 Hq; apply Fa, in_or_app; left; exact Hq|exact Hm]).
    rewrite length_app in Hm. lia.
  Qed.

  (** ** PC79 *)
  Theorem ngx_conn_evidence : Evidence ist iev (I.kst * I.nst) (option nev) IInit IStep lab NC.CNInit (NC.CNStep early hostv) pi Inv Env.
  Proof. split; [exact conn_init|exact conn_internal|exact conn_obs|exact conn_envback]. Qed.

  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hpart : forall b, concat (part b) = b.

  Theorem ngx_conn_profile :
    ConformsOn ist iev st nev nev IInit IStep (obind iev (option nev) nev lab (fun l => l))
      SInit (NStep D.lim early hostv) (@Some nev) (fun _ i => Env i).
  Proof.
    apply (EN.ngx_impl_profile early hostv part Hh Hpart ist iev IInit IStep lab pi Inv Env ngx_conn_evidence).
    intros i (Fa & _). exact Fa.
  Qed.
End Conn.
