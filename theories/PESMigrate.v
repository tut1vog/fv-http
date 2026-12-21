(** * PES-III-C1 (PES69): the ES-FINAL contract record from component
    contracts, and ES-FINAL's conclusions recovered.

    [pes69] builds [ESE2E.E2EContracts], with [Sy := P3Codec.SyAbs ae ad],
    from: the Profile premises of [PESContracts.pes06_contracts] (for
    [c_faithful], [c_stable], [c_faith], [c_stab]); P3-III-C1's codec
    component contracts and two local initial-table facts (for
    [c_sy_init], [c_sy_step], through [PESCodec.pes64_fields]); a client
    classifier Profile correct against [info_st] and total at one state
    (for [c_info], [PESCross.pes65_info]); two local context contracts
    and the cross-component intent contract (for [c_ctx],
    [PESCross.pes67_ctx]); the validator-refines-parser contract (for
    [c_hv], [PESCross.pes67_hv]); and the seven other fields unchanged.
    [pes69_final] then gives all four conclusions of [ESFinal.es_final].
    ES-FINAL's definitions are not changed; the stateful reader is not
    migrated here (PES-O23).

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
From FvHttp Require IPIntent P3Core P3Codec PESCodec PESCross.
From FvHttp Require Import PESContracts.
Import ListNotations.

Section Migrate.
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

(** The premises, grouped by where they come from.  None of them is an
    ES field renamed: the codec, classifier, context and method groups
    are component contracts (P3-III-C1, PES65, PES67) or a separate
    cross-component contract ([XIntent]); the last group is the ES
    fields that stay as they are. *)
Definition ProfileContracts : Prop :=
  PContract I b /\ CompatB b L /\ (forall q, qw_bytes (tw q) = Tf q) /\ (forall q, Legal H R (list field) sfin q -> L (tw q)).
Definition CodecContracts : Prop :=
  P3Codec.EncContract enc (fun _ => True) interp upd ae /\ P3Codec.DecContract dec interp upd ad /\
  PESCodec.EncInit en0 ae t0 /\ PESCodec.DecInit d0 ad t0.
Definition InfoContracts : Prop :=
  PESCross.ProjInfo info Pi /\ PESCross.InfoCorrect Pi /\ PESCross.TotalAt Pi si.
Definition CtxContracts : Prop :=
  PESCross.LCtxD request Ii Ctx lctx S1 ictx /\ PESCross.LCtxR V Ii Ctx qctx S2 ictx /\
  PESCross.XIntent qwrite V V request Ii Ctx qw_view eq fwd S1 S2 ictx.
Definition HvContract : Prop := PESCross.HvRefines H p hv hm.
Definition RemainingES : Prop :=
  RdOnline Rsp Bb Ctx ser wok cls rd eqv /\
  Mono H Tp /\ PrefixC H R hd bd Tf Tp /\ FinC H R (list field) hd bd sfin /\ IVSound H R (list field) sfin iv /\
  LimC H R (list field) sfin Tf slim /\ ef [] = None.

(** PES69: the contract record from component contracts. *)
Theorem pes69 : ProfileContracts -> CodecContracts -> InfoContracts -> CtxContracts -> HvContract -> RemainingES -> C.
Proof.
  intros (Pc & Cb & Twb & Twl) (He & Hd & Ie & Id) (Ip & Ic & It) (Hl & Hq & Hx) Hh (On & Mo & Pr & Fc & Iv & Lc & Ef).
  destruct (PESCodec.pes64_fields enc dec en0 d0 interp upd ae ad t0 He Hd Ie Id) as ((Si & Ss) & _).
  eapply pes06_contracts;
    [exact Pc | exact Cb | exact Twb | exact Twl | exact Si | exact Ss | exact (PESCross.pes65_info info Pi si Ip Ic It)
    | exact On | exact (PESCross.pes67_ctx qwrite V V request Ii Ctx qw_view eq fwd qctx lctx S1 S2 ictx Hl Hq Hx)
    | exact Mo | exact Pr | exact Fc | exact Iv | exact Lc | exact Ef | exact (proj1 (PESCross.pes67_hv H p hv hm) Hh)].
Qed.

(** PES69, ES-FINAL recovered: both paths' end-to-end safety and at most
    one validated final delivery per stream on both paths, the four
    conclusions of [ESFinal.es_final], unweakened. *)
Theorem pes69_final : ProfileContracts -> CodecContracts -> InfoContracts -> CtxContracts -> HvContract -> RemainingES ->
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
  intros Pf Cd If Cx Hv Rm.
  exact (@es_final Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy t byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd N
           Rsp fin Bb Ctx ser wok cls rd eqv qctx lctx rofb H R V P hv hd bd sfin Tf Tp iv slim (impl_mr I) (tobs R tw) rf ef hm rofs
           (pes69 Pf Cd If Cx Hv Rm)).
Qed.
End Migrate.
