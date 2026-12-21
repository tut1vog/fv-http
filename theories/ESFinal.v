(** * ES-F03 (file ESFinal): the unified entry of ES v1.0 and INV v1.0

    One section over one set of parameters for both paths, one record of
    contracts ([ESE2E.E2EContracts]), and the main statements of the
    execution-semantics line in the form they are frozen
    (scripts/es-freeze.py, docs/es-v1-freeze.txt, docs/inv-v1-freeze.txt):

    - [es_final]: every reachable state of the full-buffering path
      ([ESXResp.YR]) and of the streaming path ([ESXStream.ZR]) is
      [EndToEndSafe] (ES350), and every execution of either path makes at
      most one validated final delivery on each stream (ES-F01);
    - [es_final_body]: on the streaming path a normal answer answers a
      request whose whole body is the DATA its stream received, unless
      the stream's request is bad (INV235);
    - [inv_final]: the invariants behind them hold at every reachable
      state: [YInv] and [YSync] (INV-XXI, INV-XXII), [ZInv] (INV-XXIII)
      and [VBody] (INV-XXIV).

    Nothing here is new mathematics: each statement is a conjunction of
    theorems proved in the files of ES-VI-E3 to ES-VI-F3, instantiated at
    the same parameters. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint INVJLife.
From FvHttp Require H2Frame H2Msg H2Resp.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame INVFrame ESFrameMain
  ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXRoute ESRespConv ESXResp ESXSync.
From FvHttp Require Import ESStream ESStreamLife ESStreamResp ESStreamRoute ESXStream.
From FvHttp Require Import ESE2E ESE2EBody ESE2EOnce.
Import ListNotations.

Section Final.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable Ex : Type.
Variable enc : Ex -> list field -> Ex * bytes.
Variable en0 : Ex.
Variable Sy : Ex -> D -> Prop.
(** The full-buffering back end (ES180) and its conversion. *)
Variable t : tprofile.
Variables (A Wr Qv Q' : Type) (wb : Wr -> list A) (view : Wr -> Qv) (Rv : Q' -> Qv -> Prop) (Pw : Wr -> Prop) (mr : mreader Q' A).
Variable fwd : request -> Wr.
Variable N : nat.
Variable Rsp : Type.
Variable fin : Rsp -> bool.
Variables (Bb Ctx : Type) (ser : Ctx -> Rsp -> list Bb) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
Variable rd : Ctx -> bool -> list Bb -> option (Rsp * list Bb * bool).
Variable eqv : Rsp -> Rsp -> Prop.
Variables (qctx : Q' -> Ctx) (lctx : request -> Ctx).
Variable rofb : Rsp -> Response.response.
(** The streaming front end (ES300) and its conversion. *)
Variables (H R B P : Type).
Variable hv : list field -> option H.
Variable hd : R -> H.
Variable bd : R -> bytes.
Variable sfin : H -> bytes -> list field -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable slim : H -> nat.
Variable bp : mreader B byte.
Variable Obs : R -> B -> Prop.
Variable rf : B -> P.
Variable ef : bytes -> option P.
Variable hm : H -> bytes.
Variable rofs : P -> Response.response.


Local Abbreviation C := (E2EContracts d0 dec info p Ex enc en0 Sy A Wr Qv Q' wb view Rv Pw mr fwd Rsp Bb Ctx ser wok cls rd eqv qctx lctx
                           H R B P hv hd bd sfin Tf Tp iv slim bp Obs ef hm).
Local Abbreviation YRx := (YR lim d0 dec info qd0 qdec p W2 t A Wr Q' wb Pw mr fwd N Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc en0).
Local Abbreviation ZRx := (@ZR Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 H R B P hv sfin Tf Tp iv slim bp rf ef rofs).
Local Abbreviation YStepx := (YStep lim d0 dec info qd0 qdec p W2 t A Wr Q' wb Pw mr fwd Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc).
Local Abbreviation ZStx := (ZSt lim d0 dec info qd0 qdec p W2 Ex enc H R B P hv sfin Tf Tp iv slim bp rf ef rofs).
Local Abbreviation ylabx := (ylab lim d0 dec info qd0 qdec p W2 A Wr Q' Rsp Bb Ctx Ex).
Local Abbreviation zlabx := (zlab lim d0 dec info qd0 qdec p W2 Ex H R B P).
Local Abbreviation yrsx := (@yrs Q D E A Wr Q' Rsp Bb Ctx Ex).
Local Abbreviation yevx := (@yev Q Wr Rsp).
Local Abbreviation zstx := (@zst Q D E Ex H R B P).
Local Abbreviation step2 := (ESBi.bstep lim d0 dec info qd0 qdec p W2).
Local Abbreviation zb := (@ESXStream.zb Q D E Ex H R B P).
Local Abbreviation zw := (@ESXStream.zw Q D E Ex H R B P).
Local Abbreviation zrt := (@ESXStream.zrt Q D E Ex H R B P).
Local Abbreviation SafeBx := (@SafeB Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy t A Wr Qv Q' view Rv fwd Rsp Bb Ctx rofb).
Local Abbreviation SafeSx := (@SafeS Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy H R B P hm rofs).

(** ES v1.0: the end-to-end theorem (ES350) and at most one validated
    final delivery per stream along every execution (ES-F01), for both
    paths, under one record of contracts. *)
Theorem es_final (Cs : C) :
  (forall Y, YRx Y -> SafeBx Y) /\ (forall Z, ZRx Z -> SafeSx Z) /\
  (forall Y L Y' x, Tr yrsx yevx YStepx ylabx Y L Y' -> dcount x L <= 1) /\
  (forall Z L Z' x, Tr zstx zev ZStx zlabx Z L Z' -> dcount x L <= 1).
Proof.
  destruct (@es350 Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy t A Wr Qv Q' wb view Rv Pw mr fwd N Rsp fin Bb Ctx ser wok cls rd eqv qctx lctx rofb
              H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef hm rofs Cs) as (Hb & Hs).
  split; [exact Hb|]. split; [exact Hs|]. split.
  - intros Y L Y' x T. exact (proj1 (@es_f01_buffered Q D E lim d0 dec info qd0 qdec p W2 t A Wr Q' wb Pw mr fwd Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc Y L Y' x T)).
  - intros Z L Z' x T. exact (proj1 (@es_f01_streaming Q D E lim d0 dec info qd0 qdec p W2 Ex enc H R B P hv sfin Tf Tp iv slim bp rf ef rofs Z L Z' x T)).
Qed.

(** INV235 at the entry: the whole body on the streaming normal path. *)
Theorem es_final_body (Cs : C) Z e2 s' l x mt M : ZRx Z -> step2 (zb Z) e2 = Some (s', l) -> bresp l = Some (x, mt, M) ->
  exists n r f F j rq h y,
    nth_error (zrt Z) n = Some (x, Some (mt, r, F)) /\ nth_error (ESStreamRoute.sfw H R B P key (zw Z)) n = Some (x, r, f, true) /\
    ESStreamRoute.look key (ESStreamRoute.sm H R B P key (zw Z)) j = Some x /\ ESXStream.sR H R B P (zw Z) j = Some rq /\
    ESStreamLife.l_h H R rq = Some h /\ hm h = mt /\
    qfind (bqs (zb Z)) x = Some y /\ prefix (ESStreamLife.l_in H R rq) (dbody y) /\
    RespValid p mt M /\ cv_seq p mt [] (rofs r) = Some M /\
    (f = false -> exists q, ESStreamLife.l_q H R rq = Some q /\ bd q = ESStreamLife.l_in H R rq /\
       ((qph y = RDone /\ ESStreamLife.l_in H R rq = dbody y /\ bd q = dbody y /\ mbody (qacc y) = dbody y) \/ qph y = RBad)).
Proof.
  destruct Cs as [Si Ss Hi _ _ _ _ Mo Pc Fc Iv Lc Fa Sb Ef Hv].
  exact (@es345_body Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy Si Ss H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
    Mo Pc Fc Iv Lc Fa Sb Ef hm Hv rofs Hi Z e2 s' l x mt M).
Qed.

(** INV v1.0: the invariants behind [es_final] at every reachable state
    of either path, under the same record of contracts. *)
Theorem inv_final (Cs : C) :
  (forall Y, YRx Y ->
     @YInv Q D E lim d0 dec info qd0 qdec p W2 t A Wr Q' wb Pw mr fwd N Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc Y /\
     @YSync Q D E dec info p A Wr Q' Rsp Bb Ctx rofb Ex en0 Sy Y) /\
  (forall Z, ZRx Z ->
     @ZInv Q D E lim dec info p W2 Ex enc en0 Sy H R B P sfin Tf Tp slim Obs rf hm rofs Z /\ @VBody Q D E Ex H R B P Z).
Proof.
  destruct Cs as [Si Ss Hi _ _ _ _ Mo Pc Fc Iv Lc Fa Sb Ef Hv]. split.
  - intros Y Hy. split.
    + exact (@yinv_reach Q D E lim d0 dec info qd0 qdec p W2 t A Wr Q' wb Pw mr fwd N Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc en0 Y Hy).
    + exact (@ysync_reach Q D E lim d0 dec info qd0 qdec p W2 t A Wr Q' wb Pw mr fwd N Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc en0 Sy Si Ss Y Hy).
  - intros Z Hz. split.
    + exact (@zinv_reach Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy Si Ss H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
               Mo Pc Fc Iv Lc Fa Sb Ef hm Hv rofs Z Hz).
    + exact (@body_reach Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy Si Ss H R B P hv hd bd sfin Tf Tp iv slim bp Obs rf ef
               Mo Pc Fc Iv Lc Fa Sb Ef hm Hv rofs Z Hz).
Qed.

End Final.
