(** * IV1240 (file WireLen): nginx's request, with no bound on the octets

    [IVNgxState.wire_idec] and [NgxHF.request_same] ask that all the octets
    looked at are fewer than 2^63 - 10.  Here are the same results with no
    bound, however the body is read.  For a chunked body it is not needed
    either: nginx looks at the size before each octet of the size line, so a
    chunk whose data it takes has fewer than 2^59 octets
    ([CallerBody.small_run]).

    - [wire_any]: what nginx accepts is what the reference decides;
    - [request_any]: and it is the request that HF reads;
    - [request_len] (IV1240): the same for a request that nginx did not take
      as chunked ([ob_chunked]), as [BodyCount] uses it.
    The proofs are those of the two theorems named, but for that premise.
    No axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import List ZArith Lia Bool.
From FvHttp Require Import Bytes Spec NgxReq.
From NginxFV Require SpecPrhHeader SpecPrhCall SpecHeadersIn SpecHostCheck SpecKeepalive SpecHost SpecTarget SpecProcessLine SpecChunked SpecBodyCaller.
From NginxFV Require SpecLineCaller SpecHeader SpecHeaderCaller.
From FvNgxBridge Require ReqLineStep ImplDecide PCNgxDecide CallerCompose CallerHandoff.
From FvNgxBridge Require Import IVNgxState.
From IVHF Require Import NgxHF.
From FvHttp Require NgxFull NgxPolicy.
From FvNgxBridge Require IVNgxClose IVNgxHand IVNgxTarget IVNgxHost IVNgxPrh IVNgxObs IVNgxAgent IVNgxReqState IVNgxSemCall IVNgxSemRun IVNgxSemObs.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := FvNgxBridge.IVNgxReqState.
Module SC := FvNgxBridge.IVNgxSemCall.
Module G := FvNgxBridge.IVNgxSemRun.
Module SO := FvNgxBridge.IVNgxSemObs.
Module RL := NginxFV.SpecRequestLine.
Module S := NginxFV.SpecHeadersIn.
Module P := NginxFV.SpecPrhHeader.
Module PC := NginxFV.SpecPrhCall.
Module K := NginxFV.SpecKeepalive.
Module HK := NginxFV.SpecHostCheck.
Module ST := NginxFV.SpecTarget.
Module D := FvNgxBridge.ImplDecide.
Module HA := FvNgxBridge.IVNgxHand.
Module HP := FvNgxBridge.IVNgxPrh.
Module CL := FvNgxBridge.IVNgxClose.
Local Abbreviation pl s := (RL.parse s 0 RL.fresh).

Theorem wire_any on Srv V Call Disp PCall TgtR KR early w r out rest : SC.Calls on V Call Disp PCall TgtR KR ->
  SpecChunked.bytes_ok w ->
  SO.WRun Q.conf_default Srv V Call Disp PCall TgtR KR w (SO.RsAcc r out rest) ->
  let l := SO.ob_line r in
  let y := D.CAcc (D.CReq (SO.lo_method l) (SO.lo_target l) (SO.lo_version l) (SO.ob_fields r) out) rest
             (SO.ob_closes r || early (D.bs (SO.lo_method l)) (D.bs (SO.lo_target l))) in
  PCNgxDecide.IDec early (HK.HostP V) (HA.HandP Call Disp) (PC.PrhP PCall) TgtR (CL.CloseK KR) w y /\ y = D.c_req early w.
Proof.
  intros [A1 A2 A3 A4 A5] Bw H. inversion H as [|w1 c1 z j S1 Ok Es J Dj Ev| | | |w1 c1 k1 c2 kh m r3 out' e3 z q t o c S1 Ok Pk S2 Dn Es J B];
    [destruct Dj as [->|[t ->]]; discriminate Ev|]. subst.
  cbn [SO.obs_of SO.ob_line SO.ob_fields SO.ob_closes SO.ob_chunked SO.lobs_of SO.lo_method SO.lo_target SO.lo_version]. cbv zeta.
  assert (Eq : Q.rq_cl q = P.out_content_length_n o /\ Q.rq_ch q = P.out_chunked o /\ Q.rq_line q = SO.stream c1 c2 r3 z).
  { inversion J as [| | | |q0 q1 q2 q3 o' q4 t' k F L W H1 T Pr O Tg Kr]; subst. destruct (line_at _ _ _ F L) as (B1 & N1 & F1).
    destruct (host_keeps Srv V _ _ _ H1 B1 N1 F1) as (B2 & N2 & F2 & _). destruct (head_keeps Srv Call Disp _ _ _ _ T B2 N2 F2) as (B3 & _).
    destruct Pr as (x & _ & _ & _ & ->). split; [reflexivity|]. split; [reflexivity|]. exact (proj1 (proj2 (proj2 B3))). }
  destruct Eq as (Ecl & Ech & Eln).
  assert (Bh : Forall (fun f => Forall ST.isb (fst f) /\ Forall ST.isb (snd f)) (SpecHeaderCaller.h_fs c2)).
  { apply (hstar_bytes _ _ S2); [|constructor]. apply Forall_app in Bw as [_ Bw]. rewrite app_assoc in Bw. apply Forall_app in Bw as [Bw _].
    assert (Gr : exists r, r3 = SpecHeaderCaller.hbuf c2 ++ r) by (destruct (CallerHandoff.body_at_grow _ _ _ _ _ _ (body_run_at o _ _ _ _ _ _ _ Ecl Ech B)) as (rb & Eb); eauto).
    destruct Gr as (rb & ->). rewrite app_assoc in Bw. apply Forall_app in Bw as [Bw _]. unfold SpecHeaderCaller.hbuf in Bw. rewrite firstn_skipn in Bw. exact Bw. }
  rewrite <- (lines_of _ Bh) in J.
  assert (Rw : RL.r_rc (pl (SO.stream c1 c2 r3 z)) = RL.NGX_OK /\ Q.rq_p q = RL.r_st (pl (SO.stream c1 c2 r3 z)) /\ Q.rq_line q = SO.stream c1 c2 r3 z).
  { destruct (joint_local on Srv V Call Disp PCall TgtR KR A2 A3 _ _ _ _ _ _ J) as (ver & st & C1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & C2 & _).
    split; [exact C1|]. split; [exact C2|]. exact Eln. }
  destruct Rw as (Rw & Ep & El).
  destruct (SO.method_ptrs _ Bw Rw) as (a & e & Pa & Pe & Ra & Em). rewrite Ep, El, Em, seg_zsl by lia.
  rewrite <- Ep in Pa, Pe.
  assert (Lz : CallerCompose.BodyLater o r3 z).
  { intros _. unfold SO.stream in Bw. do 3 apply Forall_app in Bw as [_ Bw]. exact Bw. }
  exact (joint_idec on Srv V Call Disp PCall TgtR KR A2 A3 A1 (target_of_calls _ A4) A5 early _ w1 c1 k1 c2 kh m r3 out e3 z a e q t o c
    J S1 Ok Pk S2 Dn eq_refl Pa Pe (body_run_at o _ _ _ _ _ _ _ Ecl Ech B) Lz).
Qed.

(** ** And HF *)
Section Ngx.
  Variables (on : SC.S.guard -> bool) (Srv : Q.srvR) (V : list Z -> bool -> Prop) (Call : SC.S.CallR) (Disp : SC.S.DispR)
    (PCall : SC.P.prh_in -> SC.P.prh_out -> Prop) (TgtR : list Z -> list Z -> Prop) (KR : SC.K.ka_in -> Z -> Prop).
  Hypothesis CS : SC.Calls on V Call Disp PCall TgtR KR.
  Local Abbreviation enc := ReqLineStep.zs.
  Local Abbreviation dec := D.bs.
  Local Abbreviation Accepts := (NgxHF.Accepts Srv V Call Disp PCall TgtR KR).
  Lemma model_any x r body rest : Accepts x r body rest ->
    exists m t v fs b y c, NgxReq.ngx_req ImplDecide.lim x = NgxReq.NAccept m t v fs b y c /\
      SO.lo_method (SO.ob_line r) = enc m /\ SO.lo_target (SO.ob_line r) = enc t /\ D.vdec (SO.lo_version (SO.ob_line r)) = v /\
      SO.ob_fields r = map (fun f => (enc (fst f), enc (snd f))) fs /\ body = enc b /\ rest = enc y.
  Proof.
    intros A. set (e := fun _ _ : bytes => false).
    pose proof (proj2 (wire_any on Srv V Call Disp PCall TgtR KR e (enc x) r body rest CS (NgxHF.enc_ok x) A)) as E. cbv zeta in E.
    pose proof (D.c_req_refines e x) as R. rewrite <- E in R. rewrite D.c_req_enc in E. unfold NgxPolicy.ngx_full_mr_close in E, R.
    destruct (NgxReq.ngx_req ImplDecide.lim x) as [m t v fs b y c| |]; try discriminate E.
    cbn [D.cenc] in E. injection E as E1 E2 E3 E4 E5 E6. cbn [D.aout] in R. injection R as _ _ R3 _ _ _.
    exists m, t, v, fs, b, y, c. repeat (split; [first [reflexivity|assumption]|]). assumption.
  Qed.
  Theorem request_any p x r body rest q y c : Reader p ->
    Req p x q y c -> Accepts x r body rest -> Corresponds q (ngx_reads r body) /\ rest = enc y.
  Proof.
    intros P H A. destruct (model_any x r body rest A) as (m & t & v & fs & b & y' & c' & N & E1 & E2 & E3 & E4 & -> & ->).
    destruct (NgxFull.ngx_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ P N H) as (H1 & H2 & H3 & -> & H5 & H6).
    split; [|reflexivity]. unfold ngx_reads, ows_free, ngx_request. constructor; cbn [req_method req_target req_version req_fields req_body req_trailers];
      rewrite ?E1, ?E2, ?E3, ?E4, ?D.bpair_zs, ?D.bs_zs; auto.
  Qed.
  (** IV1240 *)
  Corollary request_len p x r body rest q y c : Reader p -> SO.ob_chunked r <> 1 ->
    Req p x q y c -> Accepts x r body rest -> Corresponds q (ngx_reads r body) /\ rest = enc y.
  Proof. intros P _. exact (request_any p x r body rest q y c P). Qed.
End Ngx.
