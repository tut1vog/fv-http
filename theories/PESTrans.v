(** * PES-III-C1 (PES66): the full-buffering translator Profile against
    the ES full-buffering execution.

    P3-III-C1's translator [P3Codec.TransP p t] takes one complete
    HTTP/2 message (head, DATA, trailers) and outputs the checked
    HTTP/1.1 rendering [Some (serialize t q)] of the request [q] that
    [H2Msg.accept] accepted when [h1_ok t q], or a local refusal [None].
    ES's full-buffering path (ES-VI-E1, [ESXHttp]) dispatches requests
    on an execution [J].

    - [pes66]: every dispatch [(g1, r)] of a reachable execution comes
      from a message [m] and a request [q] with [r = h1_req t q]; on that
      message [TransP] has the one-step observation whose output is
      [Some (serialize t q)] if [h1_ok t q] and [None] otherwise.  The
      correspondence is at the level of the accepted request: the
      translator's input is the message ES accepted, and ES's dispatched
      request is the request [TransP] renders.
    - The two are not the same component: ES dispatches [h1_req t q]
      whether or not [h1_ok t q] holds, and the bytes ES's back end reads
      are written by the forwarder ([fwdx], [qw_bytes]), not by
      [serialize].  So [P3Codec.trans_sem] (the back end reads the
      rendering) is a statement about [TransP]'s bytes, and not about
      the bytes of the ES execution; translator behaviour and
      downstream reader compatibility stay separate.
    - [pes66_inst]: the existing two-request execution of [ESXWitness]
      gives a non-empty instance: a dispatch for which the translator
      outputs a rendering.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame INVFrame ESFrameMain
  ESMsg ESMsgFrame INVMsg ESMsgMain ESMsgWitness ESReq ESBi INVBi ESBiMain ESBiWitness.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXHttp.
From FvHttp Require P3Core P3Codec ESXWitness.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.

Lemma trans_one p t m : P3Core.SObs (P3Codec.TransP p t) [m] [P3Codec.trchk p t m].
Proof. apply P3Core.of_rel_sobs. constructor; [reflexivity | constructor]. Qed.

Section Trans.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable t : tprofile.
Variable N : nat.
Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).

Local Abbreviation fw := (fwdx hostv buffering part).
Local Abbreviation HXR := (XReach lim d0 dec info qd0 qdec p W2 t byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw N
                             response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hostv buffering part)).
Local Abbreviation xh1 := (@ESXJoint.xh1 Q D E byte qwrite Q3 response byte bytes).
Local Abbreviation xmap := (@ESXJoint.xmap Q D E byte qwrite Q3 response byte bytes).
Local Abbreviation hdisp := (fun J => jdisp byte qwrite Q3 request response byte bytes (xh1 J)).

Theorem pes66 J pp g1 r : HXR J -> nth_error (hdisp J) pp = Some (g1, r) ->
  exists x q m, nth_error (xmap J) g1 = Some (x, q) /\ r = h1_req t q /\ minfo m = [] /\
    H2Msg.accept p (mhead m) [mbody m] (mtrail m) = Some q /\
    P3Core.SObs (P3Codec.TransP p t) [(mhead m, [mbody m], mtrail m)] [if h1_ok t q then Some (serialize t q) else None].
Proof.
  intros H Ed. destruct (hx_accept lim d0 dec info qd0 qdec p W2 t N hostv buffering part J pp g1 r H Ed) as (x & q & m & Em & Er & Mi & A).
  exists x, q, m. split; [exact Em|]. split; [exact Er|]. split; [exact Mi|]. split; [exact A|].
  assert (Tc : P3Codec.trchk p t (mhead m, [mbody m], mtrail m) = if h1_ok t q then Some (serialize t q) else None)
    by (unfold P3Codec.trchk; rewrite A; reflexivity).
  rewrite <- Tc. apply trans_one.
Qed.
End Trans.

Lemma qp_refused : h1_ok t_base ESXWitness.qp = false.
Proof. vm_compute. reflexivity. Qed.

(** The gap, on the existing two-request execution of [ESXWitness]: ES
    dispatches the HTTP/1.1 downgrade of [qp], and on the message it came
    from the translator Profile refuses ([h1_ok] fails: [h1_req t_base qp]
    is not in the serialiser's clean class; ES's path writes it through
    the forwarder [fwdx] instead).  So the translator Profile is not a
    projection of ES's full-buffering path: ES's dispatch is not
    conditioned on the translator's check. *)
Theorem pes66_gap :
  exists J : @ESXJoint.xst nat nat nat byte qwrite Q3 response byte bytes,
    XReach 3 0 mdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) ESXWitness.fw 2
      response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx ESXWitness.hv true ESXWitness.prt) J /\
    exists m, nth_error (jdisp byte qwrite Q3 request response byte bytes (ESXJoint.xh1 _ _ _ _ _ _ J)) 0 = Some (1, ESXWitness.tq ESXWitness.qp) /\
      H2Msg.accept mprof (mhead m) [mbody m] (mtrail m) = Some ESXWitness.qp /\
      P3Core.SObs (P3Codec.TransP mprof t_base) [(mhead m, [mbody m], mtrail m)] [None].
Proof.
  destruct ESXWitness.xw_run as (J & H & Xm & Jd & _).
  assert (Ed : nth_error (jdisp byte qwrite Q3 request response byte bytes (ESXJoint.xh1 _ _ _ _ _ _ J)) 0 = Some (1, ESXWitness.tq ESXWitness.qp))
    by (rewrite Jd; reflexivity).
  destruct (pes66 3 0 mdec minfo_st 0 mdec mprof bW t_base 2 ESXWitness.hv true ESXWitness.prt J 0 1 _ H Ed) as (x & q & m & Em & _ & _ & A & O).
  rewrite Xm in Em. cbn in Em. injection Em as _ <-.
  exists J. split; [exact H|]. exists m. split; [exact Ed|]. split; [exact A|].
  rewrite qp_refused in O. exact O.
Qed.

(** A non-empty positive instance of the translator Profile: the
    baseline GET of [H2Trans] is accepted, clean, and rendered; with the
    content-length framed from the data, every back end reads the
    rendering as the downgrade ([P3Codec.trans_sem]). *)
Theorem pes66_pos :
  exists q, H2Msg.accept H2Msg.p_loose H2Msg.fl_get [] [] = Some q /\ h1_ok t_base q = true /\
    P3Core.SObs (P3Codec.TransP H2Msg.p_loose t_base) [(H2Msg.fl_get, [], [])] [Some (serialize t_base q)].
Proof.
  destruct (H2Msg.accept H2Msg.p_loose H2Msg.fl_get [] []) as [q|] eqn:A; [| vm_compute in A; discriminate A].
  assert (K : h1_ok t_base q = true).
  { pose proof ex_get_clean as C. rewrite A in C. exact C. }
  exists q. split; [reflexivity|]. split; [exact K|].
  assert (Tc : P3Codec.trchk H2Msg.p_loose t_base (H2Msg.fl_get, [], []) = Some (serialize t_base q))
    by (unfold P3Codec.trchk; rewrite A, K; reflexivity).
  rewrite <- Tc. apply trans_one.
Qed.
