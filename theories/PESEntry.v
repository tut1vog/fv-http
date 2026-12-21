(** * PES-III-C2-B (PES97-PES99): the two contract entries

    PES97 (docs/pes-v10.md) audits every use of [ESStream.PrefixC] in
    the ES-FINAL proof chain: the two direct uses
    ([ESStreamLife.done_cv], [ESStreamLife.unfinished_strict]) are at a
    request [q] with [fin h b t = Some q] in hand, so a legal request.
    The frozen lemmas still take the universal field as a Section
    hypothesis; they are not rewritten.

    - [pes99], [pes99_final] (universal entry): the original
      [E2EContracts] and the four conclusions of [ESFinal.es_final], with
      [c_online] and [c_ef] now from P3-III-C2-B's response components
      ([RespContracts], [PESResp]); [PrefixC] and [LimC] stay as
      premises.
    - [pes99_legal], [pes99_legal_final] (legal-domain entry): the same
      frozen theorem instantiated at [RL], the requests [sfin] produces,
      with [sfin] returning its result paired with the legality evidence
      ([sfinL]).  On [RL] the universal [PrefixC] is [PrefixL] on [R]
      ([prefixc_RL]), so the translator's full-output contracts replace
      [PrefixC]; only [LimC] stays.  These conclusions are about the
      instance at [RL]; relating its executions to the instance at [R]
      is not proved (PES-O36).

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
From FvHttp Require P3Stream PESStream PESStreamMigrate P3Resp PESResp.
From FvHttp Require Import PESContracts.
Import ListNotations.

Section Legal.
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

(** The legal requests and [sfin] with its legality evidence. *)
Definition RL : Type := { q : R | Legal H R (list field) sfin q }.

Definition opt_sig {A} (Pq : A -> Prop) (o : option A) : (forall q, o = Some q -> Pq q) -> option { q : A | Pq q } :=
  match o as o' return (forall q, o' = Some q -> Pq q) -> option { q : A | Pq q } with
  | Some q => fun Hq => Some (exist _ q (Hq q eq_refl))
  | None => fun _ => None
  end.

Lemma opt_sig_some {A} (Pq : A -> Prop) o Hq q' : opt_sig Pq o Hq = Some q' -> o = Some (proj1_sig q').
Proof. revert Hq. destruct o as [q|]; intros Hq Eo; cbn in Eo; [injection Eo as <-; reflexivity|discriminate Eo]. Qed.

Lemma opt_sig_ex {A} (Pq : A -> Prop) o Hq q : o = Some q -> exists q', opt_sig Pq o Hq = Some q' /\ proj1_sig q' = q.
Proof. revert Hq. destruct o as [q0|]; intros Hq Eo; [injection Eo as <-; eexists; split; reflexivity|discriminate Eo]. Qed.

Definition sfinL (hh : H) (x : bytes) (tt : list field) : option RL :=
  opt_sig (Legal H R (list field) sfin) (sfin hh x tt) (fun q Es => ex_intro _ hh (ex_intro _ x (ex_intro _ tt Es))).
Definition hdL (q : RL) : H := hd (proj1_sig q).
Definition bdL (q : RL) : bytes := bd (proj1_sig q).
Definition TfL (q : RL) : bytes := Tf (proj1_sig q).
Definition twL (q : RL) : qwrite := tw (proj1_sig q).

Lemma sfinL_some hh x tt q' : sfinL hh x tt = Some q' -> sfin hh x tt = Some (proj1_sig q').
Proof. apply opt_sig_some. Qed.

Lemma sfinL_ex hh x tt q : sfin hh x tt = Some q -> exists q', sfinL hh x tt = Some q' /\ proj1_sig q' = q.
Proof. apply opt_sig_ex. Qed.

(** PES98: the universal field at [RL] is the legal-domain field at [R]. *)
Theorem prefixc_RL : PESStream.PrefixL H R (list field) hd bd sfin Tf Tp <-> PrefixC H RL hdL bdL TfL Tp.
Proof.
  split.
  - intros Pl [q Lq] x Px. exact (Pl q x Lq Px).
  - intros Pc q x Lq Px. exact (Pc (exist _ q Lq) x Px).
Qed.

Lemma finc_RL : FinC H R (list field) hd bd sfin -> FinC H RL (list field) hdL bdL sfinL.
Proof. intros Fc hh x tt q Es. exact (Fc hh x tt _ (sfinL_some hh x tt q Es)). Qed.

Lemma ivsound_RL : IVSound H R (list field) sfin iv -> IVSound H RL (list field) sfinL iv.
Proof.
  intros Iv hh x Es. destruct (Iv hh x Es) as (x' & tt & q & Px & F). destruct (sfinL_ex hh x' tt q F) as (q' & F' & _).
  exists x', tt, q'. split; [exact Px|exact F'].
Qed.

Lemma limc_RL : LimC H R (list field) sfin Tf slim -> LimC H RL (list field) sfinL TfL slim.
Proof. intros Lc hh x tt q Es. exact (Lc hh x tt _ (sfinL_some hh x tt q Es)). Qed.

Lemma legal_RL q : Legal H RL (list field) sfinL q -> Legal H R (list field) sfin (proj1_sig q).
Proof. intros (hh & x & tt & Es). exists hh, x, tt. exact (sfinL_some hh x tt q Es). Qed.

Local Abbreviation PC := (PESMigrate.ProfileContracts H R sfin Tf I b L tw).
Local Abbreviation PCL := (PESMigrate.ProfileContracts H RL sfinL TfL I b L twL).
Local Abbreviation CC := (PESMigrate.CodecContracts d0 dec Ex enc en0 T interp upd ae ad t0).
Local Abbreviation IC := (PESMigrate.InfoContracts info Pi si).
Local Abbreviation XC := (PESMigrate.CtxContracts fwd Ctx qctx lctx Ii S1 S2 ictx).
Local Abbreviation HC := (PESMigrate.HvContract p H hv hm).
Local Abbreviation CL := (E2EContracts d0 dec info p Ex enc en0 Sy byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd
                           Rsp Bb Ctx ser wok cls rd eqv qctx lctx H RL V P hv hdL bdL sfinL TfL Tp iv slim (impl_mr I) (tobs RL twL) ef hm).

Lemma profile_RL : PC -> PCL.
Proof.
  intros (Pc & Cb & Twb & Twl). split; [exact Pc|]. split; [exact Cb|]. split.
  - intros q. exact (Twb (proj1_sig q)).
  - intros q Lq. exact (Twl _ (legal_RL q Lq)).
Qed.

(** The translator and validator Profiles of P3-III-C2-A, at [R]. *)
Variable Ptr : @P3Core.SP (P3Stream.tin H (list field)) bytes.
Variable Vld : @P3Core.SP (P3Stream.tin H (list field)) (P3Stream.vd R).

(** The streaming component contracts of PES89, with the translator's
    full-output contracts of PES84 in place of the universal
    [PrefixC]. *)
Definition StreamL : Prop :=
  PESStreamMigrate.StreamContracts H R hd bd sfin Tp iv Ptr Vld /\
  P3Stream.TFullSound sfin Tf Ptr /\ P3Stream.TFullProg sfin Ptr.

(** The response reader and early responder Profiles of P3-III-C2-B. *)
Variable Prd : @P3Core.SP (P3Resp.rin Ctx Bb) (P3Resp.rout Rsp).
Variable Eer : @P3Core.SP bytes (option P).

(** The response component contracts (PES92-PES96): the reader's
    observations are among [RdRef]'s and it realizes [rd]; the early
    responder answers nothing on no bytes and realizes [ef]. *)
Definition RespContracts : Prop :=
  P3Compose.SObsLe Prd (P3Resp.RdRef ser wok cls eqv) /\ P3Resp.RdReal rd Prd /\
  P3Resp.ENoEmpty Eer /\ P3Resp.EfReal Eer ef.

Lemma resp_fields : RespContracts -> RdOnline Rsp Bb Ctx ser wok cls rd eqv /\ ef [] = None.
Proof.
  intros (Rl & Rr & En & Er). split; [exact (PESResp.pes95_online ser wok cls rd eqv Prd Rl Rr)|exact (PESResp.pes96 Eer ef En Er)].
Qed.

(** The universal entry: the fields still taken as they are. *)
Definition RemainingU : Prop := PrefixC H R hd bd Tf Tp /\ LimC H R (list field) sfin Tf slim.

(** PES99, universal: the original contract record, now with
    [c_online] and [c_ef] from the response components. *)
Theorem pes99 : PC -> CC -> IC -> XC -> HC -> PESStreamMigrate.StreamContracts H R hd bd sfin Tp iv Ptr Vld -> RespContracts ->
  RemainingU -> C.
Proof.
  intros Pf Cd If Cx Hv Sc Rc (Pr & Lc). destruct (resp_fields Rc) as (On & Ef).
  exact (PESStreamMigrate.pes89 d0 dec info p Ex enc en0 fwd Rsp Bb Ctx ser wok cls rd eqv qctx lctx H R P hv hd bd sfin Tf Tp
           iv slim ef hm I b L tw T interp upd ae ad t0 Pi si Ii S1 S2 ictx Ptr Vld Pf Cd If Cx Hv Sc (conj On (conj Pr (conj Lc Ef)))).
Qed.

(** The legal-domain entry: only [c_lim] stays. *)
Definition RemainingL : Prop := LimC H R (list field) sfin Tf slim.

Lemma remaining_RL : StreamL -> RespContracts -> RemainingL ->
  PESMigrate.RemainingES Rsp Bb Ctx ser wok cls rd eqv H RL P hdL bdL sfinL TfL Tp iv slim ef.
Proof.
  intros ((Pl & Pg & Vl & Vr & Vi) & Fs & Fp) Rc Lc. destruct (resp_fields Rc) as (On & Ef).
  pose proof (PESStream.pes85 hd bd sfin Vld Vl Vr) as Fc.
  split; [exact On|]. split; [exact (PESStream.pes83 Tp Ptr Pl Pg)|].
  split; [exact (proj1 prefixc_RL (PESStream.pes84 hd bd sfin Tf Tp Ptr Pl Fs Fp Fc))|].
  split; [exact (finc_RL Fc)|].
  split; [exact (ivsound_RL (PESStream.pes86 hd bd sfin iv Vld Vl Vi))|].
  split; [exact (limc_RL Lc)|exact Ef].
Qed.

(** PES99: the contract record at [RL], with no universal [PrefixC]. *)
Theorem pes99_legal : PC -> CC -> IC -> XC -> HC -> StreamL -> RespContracts -> RemainingL -> CL.
Proof.
  intros Pf Cd If Cx Hv Sc Rc Rm.
  exact (PESMigrate.pes69 d0 dec info p Ex enc en0 fwd Rsp Bb Ctx ser wok cls rd eqv qctx lctx H RL P hv hdL bdL sfinL TfL Tp
           iv slim ef hm I b L twL T interp upd ae ad t0 Pi si Ii S1 S2 ictx (profile_RL Pf) Cd If Cx Hv (remaining_RL Sc Rc Rm)).
Qed.

(** PES99: ES-FINAL's four conclusions for the instance at [RL]. *)
Theorem pes99_legal_final : PC -> CC -> IC -> XC -> HC -> StreamL -> RespContracts -> RemainingL ->
  (forall Y, @YR Q D E lim d0 dec info qd0 qdec p W2 t byte qwrite V qw_bytes L (impl_mr I) fwd N Rsp fin Bb Ctx ser wok cls rd
               qctx lctx rofb Ex enc en0 Y ->
     @SafeB Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy t byte qwrite V V qw_view eq fwd Rsp Bb Ctx rofb Y) /\
  (forall Z, @ZR Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 H RL V P hv sfinL TfL Tp iv slim (impl_mr I) rf ef rofs Z ->
     @SafeS Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy H RL V P hm rofs Z) /\
  (forall Y Lb Y' x, Tr (@yrs Q D E byte qwrite V Rsp Bb Ctx Ex) (@yev Q qwrite Rsp)
                        (YStep lim d0 dec info qd0 qdec p W2 t byte qwrite V qw_bytes L (impl_mr I) fwd Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc)
                        (ylab lim d0 dec info qd0 qdec p W2 byte qwrite V Rsp Bb Ctx Ex) Y Lb Y' -> dcount x Lb <= 1) /\
  (forall Z Lz Z' x, Tr (@zst Q D E Ex H RL V P) zev
                        (ZSt lim d0 dec info qd0 qdec p W2 Ex enc H RL V P hv sfinL TfL Tp iv slim (impl_mr I) rf ef rofs)
                        (zlab lim d0 dec info qd0 qdec p W2 Ex H RL V P) Z Lz Z' -> dcount x Lz <= 1).
Proof.
  intros Pf Cd If Cx Hv Sc Rc Rm.
  exact (@es_final Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy t byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd N
           Rsp fin Bb Ctx ser wok cls rd eqv qctx lctx rofb H RL V P hv hdL bdL sfinL TfL Tp iv slim (impl_mr I) (tobs RL twL) rf ef hm rofs
           (pes99_legal Pf Cd If Cx Hv Sc Rc Rm)).
Qed.
(** PES99, universal: ES-FINAL's four conclusions, unweakened. *)
Theorem pes99_final : PC -> CC -> IC -> XC -> HC -> PESStreamMigrate.StreamContracts H R hd bd sfin Tp iv Ptr Vld -> RespContracts -> RemainingU ->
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
  intros Pf Cd If Cx Hv Sc Rc Rm.
  exact (@es_final Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy t byte qwrite V V qw_bytes qw_view eq L (impl_mr I) fwd N
           Rsp fin Bb Ctx ser wok cls rd eqv qctx lctx rofb H R V P hv hd bd sfin Tf Tp iv slim (impl_mr I) (tobs R tw) rf ef hm rofs
           (pes99 Pf Cd If Cx Hv Sc Rc Rm)).
Qed.
End Legal.
