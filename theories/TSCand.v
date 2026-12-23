(** * TD-Σ v0.1: the first heterogeneous candidate (TDS32–TDS34)

    This module builds the candidate itself.  It is a profile space

      P_Σ = ⊎_i P_i,

    a system space S_Σ = ⊎_i S_i, the system interface
    sys_Σ (ι_i p) := ι_i (sys_i p), and the safety definition

      SD_Σ (ι_i s) := SD_i s.

    Every member is an existing local theory of the repository.  Its
    profile type, system type and safety predicate are the ones that
    theory already uses; nothing is re-encoded into a common format.
    The members' types are not made uniform (some share a type): parser profile pairs, write classes with
    a back end, browser fetch policies, server schedules, HTTP/2
    translation profiles, response proxy chains, SD hops, executions of
    the D1 domain, and the language pairs of TD-α.

    What this module proves is only what the construction needs:
    - the embedding equations (SD_Σ on ι_i is SD_i, by definition);
    - for each member, the existing safety theorem restated on the
      member's own SD (the proof is the existing one);
    - the correspondences that already hold between members (DEV and
      PAIR share a system type; SD and TDB agree with T1 on legal
      executions; TD-α systems land in T1);
    - that SD_Σ is not constant: one member's profile is safe, another
      member's profile is refuted by an existing witness.

    P_Σ is a space of candidate inputs, not of implementation profiles
    (TDS-F11).  An element is a component configuration for some members,
    a set of behaviours for MTDA, a finished legal execution for MT1 and
    MTDB, a pair of offset tables for MSD.  Having an execution does not
    give the profile that produced it.  SD_Σ = True likewise states a
    different proposition for each member (TDS-F12): the register
    evidence/td-sigma/v01.json says which common question, if any, each
    one answers.

    It proves no minimality, no necessity of heterogeneity, no
    superiority over T1, and no common abstraction.  Composition of
    systems across members is left undefined. *)

From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec.
From FvHttp Require SpRun Ambiguity ReqFwd Refine BodyDev Pair Browser ExpectTiming ConnState
  H2Msg H2Trans Downgrade DowngradeAgree Response RSer PSDefs PSH1 CompStream
  SDTrans MTSDCarrier JDDomain JDCarrier JCLocal TDBeta TDAlphaDef TDAlphaMulti TDAlphaReach
  TDAlpha TDAlphaEntry TSProto.
Import ListNotations.

(** ** The member index *)

Inductive mem :=
| MRFC     (** TS-RFC: two RFC parser profiles reading the same bytes *)
| MPS      (** TS-PS: two parsers as message readers, co-acceptance *)
| MPAIR    (** TS-PAIR: a front write class and an RFC back end *)
| MDEV     (** TS-DEV: a front write class and a deviating back end *)
| MBRW     (** TS-BROWSER: a browser fetch policy in front *)
| MTIME    (** TS-TIME: an RFC back end under a server timing schedule *)
| MH2      (** TS-H2: an HTTP/2 to HTTP/1 translation and a back end *)
| MRESP    (** TS-RESP: a response through a proxy chain *)
| MSD      (** TS-SD: write and read offset profiles as an SD hop *)
| MT1      (** TS-T1: legal executions of the D1 domain *)
| MTDB     (** TS-TDB: legal executions under the TD-β alignment view *)
| MTDA.    (** TS-TDA: the language pairs (W, R) of TD-α *)

(** ** Profile subspaces P_i *)

Definition ProfTDA : Type := (list bytes -> Prop) * (TDAlphaDef.hdesc -> Prop).

Definition P (i : mem) : Type :=
  match i with
  | MRFC => Profile * Profile
  | MPS => Profile * Profile
  | MPAIR => (ReqFwd.qwrite -> Prop) * Profile
  | MDEV => (ReqFwd.qwrite -> Prop) * BodyDev.BodyDev * Profile
  | MBRW => list bytes * Profile * bytes * list field
  | MTIME => Profile * (nat -> ExpectTiming.sact)
  | MH2 => H2Trans.tprofile * Profile
  | MRESP => Response.RProfile * Response.RProfile * bool * bool * bytes * bytes
  | MSD => list (nat * nat) * list (nat * nat)
  | MT1 => TSProto.lexec
  | MTDB => TSProto.lexec
  | MTDA => ProfTDA
  end.

(** ** System spaces S_i *)

Definition PairRel : Type := bytes -> request -> bytes -> bool -> Prop.

Definition Sys (i : mem) : Type :=
  match i with
  | MRFC => PairRel * PairRel
  | MPS => CompStream.mreader request byte * CompStream.mreader request byte
  | MPAIR => (ReqFwd.qwrite -> Prop) * ReqFwd.backend
  | MDEV => (ReqFwd.qwrite -> Prop) * ReqFwd.backend
  | MBRW => (Browser.fetch -> Prop) * (Browser.fetch -> ReqFwd.qwrite) * ReqFwd.backend
  | MTIME => nat -> ReqFwd.backend
  | MH2 => H2Trans.tprofile * Profile
  | MRESP => Response.RProfile * Response.RProfile * bool * bool * bytes * bytes
  | MSD => SDTrans.hop nat
  | MT1 => JDDomain.exec
  | MTDB => JDDomain.exec
  | MTDA => ProfTDA
  end.

(** ** System semantics interface sys_i : P_i -> S_i *)

Definition brw_allowed (f : Browser.fetch) : Prop :=
  Browser.fetch_allowed f = true /\ Browser.f_mode f <> Browser.Cors.

Definition sys (i : mem) : P i -> Sys i :=
  match i return P i -> Sys i with
  | MRFC => fun pq => (Req (fst pq), Req (snd pq))
  | MPS => fun pq => (PSH1.h1 (fst pq), PSH1.h1 (snd pq))
  | MPAIR => fun fq => (fst fq, ReqFwd.be_spec (snd fq))
  | MDEV => fun x => let '(F, d, q) := x in (F, BodyDev.be_xspec d q)
  | MBRW => fun x => let '(ms, q, hostv, ua) := x in
              (brw_allowed, Browser.br_write hostv ua, BodyDev.be_xspec (BodyDev.cl0_methods ms) q)
  | MTIME => fun x => fun j => ExpectTiming.be_sact (fst x) (snd x j)
  | MH2 => fun x => x
  | MRESP => fun x => x
  | MSD => TSProto.sd_of
  | MT1 => TSProto.ex
  | MTDB => TSProto.ex
  | MTDA => fun x => x
  end.

(** ** Local safety predicates SD_i : S_i -> Prop *)

Definition SD_rfc (s : PairRel * PairRel) : Prop :=
  forall x r1 rest1 c1 r2 rest2 c2,
    fst s x r1 rest1 c1 -> snd s x r2 rest2 c2 -> SpRun.req_sim r1 r2 /\ rest1 = rest2.

Definition SD_ps (s : CompStream.mreader request byte * CompStream.mreader request byte) : Prop :=
  PSDefs.CoAcceptUnique SpRun.req_sim (fst s) (snd s).

Definition SD_pair (s : (ReqFwd.qwrite -> Prop) * ReqFwd.backend) : Prop :=
  Refine.NoSmuggle (fst s) (snd s).

Definition SD_brw (s : (Browser.fetch -> Prop) * (Browser.fetch -> ReqFwd.qwrite) * ReqFwd.backend) : Prop :=
  let '(A, wr, be) := s in
  forall fuel fs, Forall A fs ->
    Refine.obs_prefix (Refine.observed be fuel (map wr fs)) (Refine.forwarded (map wr fs)).

Definition SD_time (bes : nat -> ReqFwd.backend) : Prop :=
  forall i fuel ws, Forall ExpectTiming.c_ok ws ->
    exists k, k <= length (ExpectTiming.csent ws) /\
      ConnState.be_cstream bes i fuel (ExpectTiming.cwire ws) =
        map ReqFwd.qw_view (firstn k (ExpectTiming.csent ws)).

Definition SD_h2 (s : H2Trans.tprofile * Profile) : Prop :=
  forall q y, DowngradeAgree.h1_ok (fst s) q = true ->
    exists r c, Exec.spec (snd s) (H2Trans.serialize (fst s) q ++ y) = OAccept r y c /\
      SpRun.req_sim (DowngradeAgree.h1_req (fst s) q) r.

Definition SD_resp (s : Response.RProfile * Response.RProfile * bool * bool * bytes * bytes) : Prop :=
  let '(rp, rq, eof, eof', m, ps) := s in
  forall x r rest c y,
    Response.Resp rp eof m x r rest c -> RSer.rser_ok m (RSer.rfwd ps m r) = true ->
    exists r' c', Response.spec_resp rq eof' m (RSer.rser (RSer.rfwd ps m r) ++ y) = Response.RAccept r' y c' /\
      Response.rsp_status r' = Response.rsp_status r /\ Response.rsp_reason r' = Response.rsp_reason r /\
      Response.rsp_body r' = Response.rsp_body r.

Definition SD_t1 (e : JDDomain.exec) : Prop := JDDomain.Legal e /\ ~ JDDomain.QCross e /\ ~ JDDomain.QEnd e.

Definition SD_tdb (e : JDDomain.exec) : Prop :=
  JDDomain.Legal e /\ TDBeta.Aligned (JDDomain.wr e) (JCLocal.marks (JDDomain.rd e)).

Definition SD (i : mem) : Sys i -> Prop :=
  match i return Sys i -> Prop with
  | MRFC => SD_rfc
  | MPS => SD_ps
  | MPAIR => SD_pair
  | MDEV => SD_pair
  | MBRW => SD_brw
  | MTIME => SD_time
  | MH2 => SD_h2
  | MRESP => SD_resp
  | MSD => MTSDCarrier.SDsafe
  | MT1 => SD_t1
  | MTDB => SD_tdb
  | MTDA => fun s => TDAlphaDef.SysSafe (fst s) (snd s)
  end.

(** ** The disjoint unions *)

Definition PSig : Type := { i : mem & P i }.
Definition SSig : Type := { i : mem & Sys i }.

Definition sysSig (p : PSig) : SSig := existT _ (projT1 p) (sys (projT1 p) (projT2 p)).
Definition SDSig (s : SSig) : Prop := SD (projT1 s) (projT2 s).

(** TDS32: the embedding equations. *)
Theorem SDSig_emb i (s : Sys i) : SDSig (existT _ i s) <-> SD i s.
Proof. reflexivity. Qed.

Theorem sysSig_emb i (p : P i) : sysSig (existT _ i p) = existT _ i (sys i p).
Proof. reflexivity. Qed.

(** A member's safety theorem on its own profile class carries over to
    P_Σ unchanged. *)
Theorem transfer i (C : P i -> Prop) :
  (forall p, C p -> SD i (sys i p)) -> forall p, C p -> SDSig (sysSig (existT _ i p)).
Proof. intros H p Cp. exact (H p Cp). Qed.

(** ** TDS33: the members' safety theorems, on their own SD *)

Theorem rfc_safe (p : P MRFC) : SD MRFC (sys MRFC p).
Proof. intros x r1 rest1 c1 r2 rest2 c2 H1 H2. exact (Ambiguity.req_unique _ _ _ _ _ _ _ _ _ H1 H2). Qed.

Theorem ps_safe (p : P MPS) : SD MPS (sys MPS p).
Proof. exact (PSH1.h1_coaccept_unique (fst p) (snd p)). Qed.

Theorem compose_safe (F W : ReqFwd.qwrite -> Prop) be :
  (forall w, F w -> W w) -> Refine.gamma W be -> SD MPAIR (F, be).
Proof. exact (Refine.compose F W be). Qed.

Theorem rfc_backend_safe q : SD MPAIR (sys MPAIR (ReqFwd.qw_ok, q)).
Proof. exact (Refine.compose_faithful _ (ReqFwd.faithful_spec q)). Qed.

(** DEV and PAIR share a system type and a safety predicate: a
    deviating back end is a PAIR system. *)
Theorem dev_is_pair F d q : SD MDEV (sys MDEV (F, d, q)) <-> SD MPAIR (F, BodyDev.be_xspec d q).
Proof. reflexivity. Qed.

(** The Kettle deviation [cl0_all] behind an nginx front is refuted:
    the existing witness [cl0_backend_smuggles] shows the back end
    observing two requests where one was forwarded. *)
Theorem dev_refuted : ~ SD MDEV (sys MDEV (Pair.ngx_front, BodyDev.cl0_all, strict)).
Proof.
  intros H. destruct BodyDev.cl0_backend_smuggles as (w & Fw & _ & E).
  destruct (H 3 [w] (Forall_cons _ Fw (Forall_nil _))) as (k & _ & K).
  cbn [sys SD SD_pair fst snd] in K. unfold Refine.observed in K. rewrite E in K.
  destruct k as [|[|k]]; cbn in K; discriminate.
Qed.

Theorem brw_safe ms q hostv ua :
  existsb (bytes_eqb Browser.m_POST) ms = false -> Browser.br_ok hostv ua ->
  SD MBRW (sys MBRW (ms, q, hostv, ua)).
Proof.
  intros Hp Hb fuel fs Hfs.
  destruct (Browser.browser_get_only_safe ms q hostv ua fuel fs Hp Hb Hfs) as (k & Hk & E).
  exists k. unfold Refine.observed, Refine.forwarded. rewrite !length_map. split; [exact Hk|].
  unfold Browser.br_conn in E. rewrite E. symmetry. apply firstn_map.
Qed.

(** A browser system is safe whenever the image of its allowed fetches
    lies in a PAIR-safe write class with the same back end. *)
Theorem brw_of_pair (A : Browser.fetch -> Prop) wr be F :
  (forall f, A f -> F (wr f)) -> SD MPAIR (F, be) -> SD MBRW (A, wr, be).
Proof.
  intros HA H fuel fs Hfs. apply H.
  apply Forall_map. exact (Forall_impl _ HA Hfs).
Qed.

Theorem time_safe q sa : (forall j, sa j <> ExpectTiming.SFinalSkip) -> SD MTIME (sys MTIME (q, sa)).
Proof. intros Hs i fuel ws Hw. exact (ExpectTiming.expect_timing_safe q sa fuel i ws Hs Hw). Qed.

Theorem h2_safe t b : H2Trans.tp_body t = Downgrade.BfClFromData -> SD MH2 (sys MH2 (t, b)).
Proof.
  intros Ht q y Hq. destruct (DowngradeAgree.from_data_reads_one b t q y Ht Hq) as (r & E & S).
  eexists r, _. split; [exact E|exact S].
Qed.

Theorem resp_safe (p : P MRESP) : SD MRESP (sys MRESP p).
Proof.
  destruct p as [[[[[rp rq] eof] eof'] m] ps]. cbn. intros x r rest c y H Hok.
  exact (RSer.no_response_splitting_through_proxy rp rq eof eof' m x r rest c ps y H Hok).
Qed.

Theorem tda_safe F (p : P MTDA) : TDAlphaReach.GuarR F (fst p) (snd p) -> SD MTDA (sys MTDA p).
Proof. exact (TDAlphaReach.guarR_sound F (fst p) (snd p)). Qed.

(** The frozen TD-α v1.0 (TDS-F13): the languages are [L_alpha] and the
    entry is [decideAlpha].  A Guaranteed verdict gives the native
    [SysSafe]; other verdicts give nothing, and [SysSafe] is not shown to
    give Guaranteed (SO-19). *)
Theorem tda_v1_safe (p : P MTDA) (a : TDAlphaEntry.AlphaEvidence (fst p) (snd p)) :
  TDAlphaEntry.decideAlpha _ _ a = TDAlpha.Guaranteed ->
  TDAlphaReach.GuarR TDAlphaMulti.L_alpha (fst p) (snd p) /\ SD MTDA (sys MTDA p).
Proof.
  intros H. split; [exact (TDAlphaEntry.decideAlpha_guar _ _ a H)|exact (TDAlphaEntry.decideAlpha_sound _ _ a H)].
Qed.

(** ** TDS34: correspondences between members *)

(** SD on the hop read off a legal execution is T1's crossing
    question. *)
Theorem sd_t1 (e : P MT1) :
  SD MSD (sys MSD (JCLocal.t1_obs (TSProto.ex e))) <-> ~ JDDomain.QCross (TSProto.ex e).
Proof.
  cbn [SD sys]. rewrite <- TSProto.sd_factor. exact (JDCarrier.cross_sd _ (proj2_sig e)).
Qed.

(** TD-β's alignment view and T1 have the same safe executions. *)
Theorem tdb_t1 (e : P MTDB) : SD MTDB (sys MTDB e) <-> SD MT1 (sys MT1 e).
Proof.
  cbn [SD sys]. unfold SD_tdb, SD_t1. pose proof (proj2_sig e) as L.
  rewrite (TDBeta.aligned_safe _ L). tauto.
Qed.

(** A TD-α system with a guarantee is a set of T1-safe executions. *)
Theorem tda_t1 F (p : P MTDA) e :
  TDAlphaReach.GuarR F (fst p) (snd p) -> TDAlphaDef.Sys (fst p) (snd p) e -> SD MT1 e.
Proof.
  intros G Y. split; [exact (TSProto.alpha_legal F _ _ e G Y)|].
  exact (TDAlphaReach.guarR_sound F _ _ G e Y).
Qed.

(** ** SD_Σ is not constant *)

Theorem sigma_nonuniform :
  (exists p : PSig, SDSig (sysSig p)) /\ (exists p : PSig, ~ SDSig (sysSig p)).
Proof.
  split.
  - exists (existT P MRFC (strict, strict)). exact (rfc_safe _).
  - exists (existT P MDEV (Pair.ngx_front, BodyDev.cl0_all, strict)). exact dev_refuted.
Qed.
