(** * PES-III-C2-A (PES89): the contract entry with the streaming fields
    from P3-III-C2-A's components

    [pes89] extends [PESMigrate.pes69]: three of [RemainingES]'s fields,
    [c_mono], [c_fin] and [c_iv], now come from the translator and
    validator Profiles of [P3Stream] ([StreamContracts], PES83, PES85,
    PES86), each for the field's original quantification range.  The
    record built is the original [ESE2E.E2EContracts], unweakened, and
    [pes89_final] recovers the four conclusions of [ESFinal.es_final].

    [c_prefix] stays in [RemainingS] as the original universal field.
    The components give it only on legal requests
    ([PESStream.pes84], [PESStream.PrefixL]); that restricted result is
    kept as its own theorem and is not used here.  [c_lim] stays as the
    execution-policy field (PES87), [c_online] and [c_ef] stay as they
    were.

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
From FvHttp Require P3Stream PESStream.
From FvHttp Require Import PESContracts.
Import ListNotations.

Section StreamMigrate.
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

(** The translator and validator Profiles of P3-III-C2-A. *)
Variable Ptr : @P3Core.SP (P3Stream.tin H (list field)) bytes.
Variable Vld : @P3Core.SP (P3Stream.tin H (list field)) (P3Stream.vd R).

Local Abbreviation PC := (PESMigrate.ProfileContracts H R sfin Tf I b L tw).
Local Abbreviation CC := (PESMigrate.CodecContracts d0 dec Ex enc en0 T interp upd ae ad t0).
Local Abbreviation IC := (PESMigrate.InfoContracts info Pi si).
Local Abbreviation XC := (PESMigrate.CtxContracts fwd Ctx qctx lctx Ii S1 S2 ictx).
Local Abbreviation HC := (PESMigrate.HvContract p H hv hm).

(** The streaming component contracts: each Profile's observations are
    among its reference's (built from the ES parameters), plus the
    translator's progress, the validator's realisation of [sfin], and
    [iv] read off the validator. *)
Definition StreamContracts : Prop :=
  P3Compose.SObsLe Ptr (P3Stream.TrRef Tp) /\ P3Stream.TProg Ptr /\
  P3Compose.SObsLe Vld (P3Stream.VRef hd bd sfin) /\ P3Stream.FinReal sfin Vld /\
  (forall h x, iv h x = true -> P3Stream.IvOf Vld h x).

(** The fields still taken as they are. *)
Definition RemainingS : Prop :=
  RdOnline Rsp Bb Ctx ser wok cls rd eqv /\ PrefixC H R hd bd Tf Tp /\
  LimC H R (list field) sfin Tf slim /\ ef [] = None.

(** PES89, the step: [RemainingES] from the streaming components and
    [RemainingS]. *)
Theorem pes89_remaining : StreamContracts -> RemainingS ->
  PESMigrate.RemainingES Rsp Bb Ctx ser wok cls rd eqv H R P hd bd sfin Tf Tp iv slim ef.
Proof.
  intros (Pl & Pg & Vl & Vr & Vi) (On & Pr & Lc & Ef).
  split; [exact On|]. split; [exact (PESStream.pes83 Tp Ptr Pl Pg)|]. split; [exact Pr|].
  split; [exact (PESStream.pes85 hd bd sfin Vld Vl Vr)|].
  split; [exact (PESStream.pes86 hd bd sfin iv Vld Vl Vi)|]. split; [exact Lc|exact Ef].
Qed.

(** PES89: the original contract record. *)
Theorem pes89 : PC -> CC -> IC -> XC -> HC -> StreamContracts -> RemainingS -> C.
Proof.
  intros Pf Cd If Cx Hv Sc Rm.
  exact (PESMigrate.pes69 d0 dec info p Ex enc en0 fwd Rsp Bb Ctx ser wok cls rd eqv qctx lctx H R P hv hd bd sfin Tf Tp
           iv slim ef hm I b L tw T interp upd ae ad t0 Pi si Ii S1 S2 ictx Pf Cd If Cx Hv (pes89_remaining Sc Rm)).
Qed.

(** PES89, ES-FINAL recovered: the four conclusions of
    [ESFinal.es_final], unweakened. *)
Theorem pes89_final : PC -> CC -> IC -> XC -> HC -> StreamContracts -> RemainingS ->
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
  intros Pf Cd If Cx Hv Sc Rm.
  exact (@es_final Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy t byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd N
           Rsp fin Bb Ctx ser wok cls rd eqv qctx lctx rofb H R V P hv hd bd sfin Tf Tp iv slim (impl_mr I) (tobs R tw) rf ef hm rofs
           (pes89 Pf Cd If Cx Hv Sc Rm)).
Qed.
End StreamMigrate.
