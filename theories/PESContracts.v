(** * PES06 (file PESContracts): the contracts of ES350 that follow from a Profile contract

    [ESE2E.E2EContracts] has sixteen fields.  docs/pes-v1.md (PES06)
    classifies each of them by what it can be derived from.  Four of them
    are about the back end's request reader and follow from a Profile
    contract of that reader ([PESH1]):

    - [c_faithful] (MIXED: Profile contract and write-language
      compatibility): [PESH1.pes_faithful];
    - [c_stable] (PROFILE): [PESH1.pes_stable];
    - [c_faith] (MIXED): [PESH1.pes_faith], given that the legal outputs
      of the streaming translation are writes of the language;
    - [c_stab] (PROFILE): [PESH1.pes_stab].

    [pes06_contracts]: with the back end's reader [PESH1.impl_mr I] on
    both paths, [PESH1.PContract I b] and [PESH1.CompatB b L] in place of
    those four fields, and the other twelve fields as they are, the whole
    record holds.  [pes06_es_final]: hence [ESFinal.es_final].

    The twelve other fields are hypotheses here, unchanged: none of them
    is derived from a Profile, and none of the four is assumed. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint INVJLife.
From FvHttp Require H2Frame H2Msg H2Resp.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame INVFrame ESFrameMain
  ESMsg ESMsgFrame INVMsg ESMsgMain ESReq ESBi INVBi ESBiMain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXRoute ESRespConv ESXResp ESXSync.
From FvHttp Require Import ESStream ESStreamLife ESStreamResp ESStreamRoute ESXStream.
From FvHttp Require Import ESE2E ESE2EBody ESE2EOnce ESFinal.
From FvHttp Require Import ILCore ILExec.
From FvHttp Require Coverage.
From FvHttp Require Import PESH1.
Import ListNotations.

Section Contracts.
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
(** The full-buffering back end reads [qwrite]s with the implementation [I]. *)
Variable t : tprofile.
Variable fwd : request -> qwrite.
Variable N : nat.
Variable Rsp : Type.
Variable fin : Rsp -> bool.
Variables (Bb Ctx : Type) (ser : Ctx -> Rsp -> list Bb) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
Variable rd : Ctx -> bool -> list Bb -> option (Rsp * list Bb * bool).
Variable eqv : Rsp -> Rsp -> Prop.
Variables (qctx : V -> Ctx) (lctx : request -> Ctx).
Variable rofb : Rsp -> Response.response.
(** The streaming front end; its back end reads with the same [I]. *)
Variables (H R P : Type).
Variable hv : list field -> option H.
Variable hd : R -> H.
Variable bd : R -> bytes.
Variable sfin : H -> bytes -> list field -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable slim : H -> nat.
Variable rf : V -> P.
Variable ef : bytes -> option P.
Variable hm : H -> bytes.
Variable rofs : P -> Response.response.
(** The implementation, its profile bound, the write language, and the
    translation's outputs read as writes. *)
Variable I : Coverage.parser.
Variable b : Profile.
Variable L : lang.
Variable tw : R -> qwrite.

Local Abbreviation C := (E2EContracts d0 dec info p Ex enc en0 Sy byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd
                           Rsp Bb Ctx ser wok cls rd eqv qctx lctx H R V P hv hd bd sfin Tf Tp iv slim (impl_mr I) (tobs R tw) ef hm).

Theorem pes06_contracts :
  (** the Profile premises, in place of c_faithful, c_stable, c_faith, c_stab *)
  PContract I b -> CompatB b L ->
  (forall q, qw_bytes (tw q) = Tf q) -> (forall q, Legal H R (list field) sfin q -> L (tw q)) ->
  (** the twelve other fields, unchanged *)
  Sy en0 d0 ->
  (forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d') ->
  (forall fs, info fs = info_st fs) ->
  RdOnline Rsp Bb Ctx ser wok cls rd eqv ->
  (forall q l, q = qw_view (fwd l) -> qctx q = lctx l) ->
  Mono H Tp -> PrefixC H R hd bd Tf Tp -> FinC H R (list field) hd bd sfin -> IVSound H R (list field) sfin iv ->
  LimC H R (list field) sfin Tf slim -> ef [] = None -> (forall fs h, hv fs = Some h -> hmeth p fs = Some (hm h)) ->
  C.
Proof.
  intros [Wf Ct] Cb Twb Twl Si Ss Hi On Cx Mo Pc Fc Iv Lc Ef Hv.
  exact (Build_E2EContracts d0 dec info p Ex enc en0 Sy byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd
           Rsp Bb Ctx ser wok cls rd eqv qctx lctx H R V P hv hd bd sfin Tf Tp iv slim (impl_mr I) (tobs R tw) ef hm
           Si Ss Hi (pes_faithful I b L Ct Cb) (pes_stable I Wf) On Cx Mo Pc Fc Iv Lc
           (pes_faith H R sfin Tf tw L Twb Twl I b Ct Cb) (pes_stab I Wf) Ef Hv).
Qed.

(** Hence the ES v1.0 entry: every reachable state of both paths is
    end-to-end safe, with the back end's reader the implementation. *)
Corollary pes06_es_final :
  PContract I b -> CompatB b L ->
  (forall q, qw_bytes (tw q) = Tf q) -> (forall q, Legal H R (list field) sfin q -> L (tw q)) ->
  Sy en0 d0 ->
  (forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d') ->
  (forall fs, info fs = info_st fs) ->
  RdOnline Rsp Bb Ctx ser wok cls rd eqv ->
  (forall q l, q = qw_view (fwd l) -> qctx q = lctx l) ->
  Mono H Tp -> PrefixC H R hd bd Tf Tp -> FinC H R (list field) hd bd sfin -> IVSound H R (list field) sfin iv ->
  LimC H R (list field) sfin Tf slim -> ef [] = None -> (forall fs h, hv fs = Some h -> hmeth p fs = Some (hm h)) ->
  (forall Y, @YR Q D E lim d0 dec info qd0 qdec p W2 t byte qwrite V qw_bytes L (impl_mr I) fwd N Rsp fin Bb Ctx ser wok cls rd
               qctx lctx rofb Ex enc en0 Y ->
     @SafeB Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy t byte qwrite V V qw_view eq fwd Rsp Bb Ctx rofb Y) /\
  (forall Z, @ZR Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 H R V P hv sfin Tf Tp iv slim (impl_mr I) rf ef rofs Z ->
     @SafeS Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy H R V P hm rofs Z).
Proof.
  intros Pc Cb Twb Twl Si Ss Hi On Cx Mo Pr Fc Iv Lc Ef Hv.
  destruct (@es_final Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy t byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd N
              Rsp fin Bb Ctx ser wok cls rd eqv qctx lctx rofb H R V P hv hd bd sfin Tf Tp iv slim (impl_mr I) (tobs R tw) rf ef hm rofs
              (pes06_contracts Pc Cb Twb Twl Si Ss Hi On Cx Mo Pr Fc Iv Lc Ef Hv)) as (A1 & A2 & _ & _).
  split; [exact A1|exact A2].
Qed.

End Contracts.
