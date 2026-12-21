(** * PES-III-D1 (PES109): ES-FINAL on the original instance from
    component contracts, with [PrefixC] only on legal requests

    [pes109_components]: the component contracts of PES89 and PES99
    (Profile, codec, classifier, context, method; translator and
    validator with the translator's full-output contracts in place of
    [PrefixC]; response reader and early responder) and [LimC] give the
    four conclusions of [ESFinal.es_final] for the original instance,
    request type [R], through [PESExec.pes109].  No universal [PrefixC]
    is assumed.

    No axiom. *)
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
From FvHttp Require IPIntent P3Core P3Codec PESCodec PESCross PESMigrate.
From FvHttp Require P3Stream PESStream PESStreamMigrate P3Resp PESResp PESExec.
From FvHttp Require Import PESContracts.
Import ListNotations.

Section ExecEntry.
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


(** The P3 codec objects: the shared reference semantics of the
    compression state, each end's abstraction, the reference initial
    table. *)
Variable T : Type.
Variables (interp : T -> bytes -> option (list field)) (upd : T -> list field -> T).
Variables (ae : Ex -> T) (ad : D -> T) (t0 : T).
(** The client's classifier Profile and one state where it is total. *)
Variable Pi : @P3Core.SP (list field) bool.
Variable si : P3Core.sp_st Pi.
(** The intent domain and the two components' interpretations. *)
Variables (Ii : Type) (S1 : IPIntent.Sem request Ii) (S2 : IPIntent.Sem V Ii) (ictx : Ii -> Ctx).

Local Abbreviation Sy := (P3Codec.SyAbs ae ad).
Local Abbreviation C := (E2EContracts d0 dec info p Ex enc en0 Sy byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd
                           Rsp Bb Ctx ser wok cls rd eqv qctx lctx H R V P hv hd bd sfin Tf Tp iv slim (impl_mr I) (tobs R tw) ef hm).

(** The component Profiles of P3-III-C2-A and P3-III-C2-B. *)
Variable Ptr : @P3Core.SP (P3Stream.tin H (list field)) bytes.
Variable Vld : @P3Core.SP (P3Stream.tin H (list field)) (P3Stream.vd R).
Variable Prd : @P3Core.SP (P3Resp.rin Ctx Bb) (P3Resp.rout Rsp).
Variable Eer : @P3Core.SP bytes (option P).

Local Abbreviation PC := (PESMigrate.ProfileContracts H R sfin Tf I b L tw).
Local Abbreviation CC := (PESMigrate.CodecContracts d0 dec Ex enc en0 T interp upd ae ad t0).
Local Abbreviation IC := (PESMigrate.InfoContracts info Pi si).
Local Abbreviation XC := (PESMigrate.CtxContracts fwd Ctx qctx lctx Ii S1 S2 ictx).
Local Abbreviation HC := (PESMigrate.HvContract p H hv hm).

Definition StreamL : Prop :=
  PESStreamMigrate.StreamContracts H R hd bd sfin Tp iv Ptr Vld /\
  P3Stream.TFullSound sfin Tf Ptr /\ P3Stream.TFullProg sfin Ptr.
Definition RespContracts : Prop :=
  P3Compose.SObsLe Prd (P3Resp.RdRef ser wok cls eqv) /\ P3Resp.RdReal rd Prd /\
  P3Resp.ENoEmpty Eer /\ P3Resp.EfReal Eer ef.
Definition RemainingL : Prop := LimC H R (list field) sfin Tf slim.

Local Abbreviation CL := (PESExec.E2EContractsL d0 dec info p Ex enc en0 Sy byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd
                           Rsp Bb Ctx ser wok cls rd eqv qctx lctx H R V P hv hd bd sfin Tf Tp iv slim (impl_mr I) (tobs R tw) ef hm).

(** The legal-domain contract record on [R], from the components. *)
Theorem pes109_contracts : PC -> CC -> IC -> XC -> HC -> StreamL -> RespContracts -> RemainingL -> CL.
Proof.
  intros ((Wf & Ct) & Cb & Twb & Twl) (He & Hd & Ie & Id) (Ip & Ic & It) (Hl & Hq & Hx) Hh ((Pl & Pg & Vl & Vr & Vi) & Fs & Fp)
    (Rl & Rr & En & Er) Lc.
  destruct (PESCodec.pes64_fields enc dec en0 d0 interp upd ae ad t0 He Hd Ie Id) as ((Si & Ss) & _).
  pose proof (PESStream.pes85 hd bd sfin Vld Vl Vr) as Fc.
  constructor.
  - exact Si.
  - exact Ss.
  - exact (PESCross.pes65_info info Pi si Ip Ic It).
  - exact (pes_faithful I b L Ct Cb).
  - exact (pes_stable I Wf).
  - exact (PESResp.pes95_online ser wok cls rd eqv Prd Rl Rr).
  - exact (PESCross.pes67_ctx qwrite V V request Ii Ctx qw_view eq fwd qctx lctx S1 S2 ictx Hl Hq Hx).
  - exact (PESStream.pes83 Tp Ptr Pl Pg).
  - exact (PESStream.pes84 hd bd sfin Tf Tp Ptr Pl Fs Fp Fc).
  - exact Fc.
  - exact (PESStream.pes86 hd bd sfin iv Vld Vl Vi).
  - exact Lc.
  - exact (pes_faith H R sfin Tf tw L Twb Twl I b Ct Cb).
  - exact (pes_stab I Wf).
  - exact (PESResp.pes96 Eer ef En Er).
  - exact (proj1 (PESCross.pes67_hv H p hv hm) Hh).
Qed.

(** PES109: ES-FINAL's four conclusions, original instance, unweakened. *)
Theorem pes109_components : PC -> CC -> IC -> XC -> HC -> StreamL -> RespContracts -> RemainingL ->
  (forall Y, @YR Q D E lim d0 dec info qd0 qdec p W2 t byte qwrite V qw_bytes L (impl_mr I) fwd N Rsp fin Bb Ctx ser wok cls rd
               qctx lctx rofb Ex enc en0 Y ->
     @SafeB Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy t byte qwrite V V qw_view eq fwd Rsp Bb Ctx rofb Y) /\
  (forall Z, @ZR Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 H R V P hv sfin Tf Tp iv slim (impl_mr I) rf ef rofs Z ->
     @SafeS Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy H R V P hm rofs Z) /\
  (forall Y Lb Y' x, Tr (@yrs Q D E byte qwrite V Rsp Bb Ctx Ex) (@yev Q qwrite Rsp)
                        (YStep lim d0 dec info qd0 qdec p W2 t byte qwrite V qw_bytes L (impl_mr I) fwd Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc)
                        (ylab lim d0 dec info qd0 qdec p W2 byte qwrite V Rsp Bb Ctx Ex) Y Lb Y' -> dcount x Lb <= 1) /\
  (forall Z Lz Z' x, Tr (@zst Q D E Ex H R V P) zev
                        (ZSt lim d0 dec info qd0 qdec p W2 Ex enc H R V P hv sfin Tf Tp iv slim (impl_mr I) rf ef rofs)
                        (zlab lim d0 dec info qd0 qdec p W2 Ex H R V P) Z Lz Z' -> dcount x Lz <= 1).
Proof.
  intros Pf Cd If Cx Hv Sc Rc Lc.
  exact (@PESExec.pes109 Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy t byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd N
           Rsp fin Bb Ctx ser wok cls rd eqv qctx lctx rofb H R V P hv hd bd sfin Tf Tp iv slim (impl_mr I) (tobs R tw) rf ef hm rofs
           (pes109_contracts Pf Cd If Cx Hv Sc Rc Lc)).
Qed.
End ExecEntry.
