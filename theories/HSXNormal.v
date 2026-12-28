(** * HS626: the first general safety theorem of HCC-X

    What does a connection have to look like for the candidate to judge
    it safe?  [NormalDir] is one direction of records in which every
    message written was read in full, with the same interval, the same
    key and the same view: [br b = bw b], no partial take, both record
    flags set.  On such a direction no clause of [XOne.DirConflict],
    [XOneH1B.Boundary] or [XOneH1B.Overlap] can hold
    ([normal_dir_noconflict]), and every written instance is taken
    ([normal_dir_taken]).

    [NormalObs] adds what the two directions together have to satisfy -
    the response keys are request keys, each key's final response is
    there, the four lifecycle tables say [Ended] at every key - and
    [normal_safe] is then the general theorem: any such observation is
    [XOneH1B.HSafe].  It is a theorem about the candidate, so it applies
    to any execution whose records have this shape, HF's or not.

    How this round is to be filed (HS-F261).  Three propositions, three
    states, and they are not to be run together:

    - a well-formed observation satisfying [NormalObs] is
      [XOneH1B.HSafe] - PROVED ([normal_safe]);
    - such an observation exists - PROVED, with [HSOne.TargetDet] as a
      premise ([one_obs_normal], [one_obs_safe]);
    - a normal HF execution necessarily produces such an observation -
      OPEN.

    [NormalDir] already asks for [br b = bw b], which is itself a large
    part of the consistency a real execution has to deliver, so the
    first proposition does not say that the protocol provides it.
    [one_obs] is a hand-built observation, not a second witness of a
    real HF execution: the real executions of this line are the ones in
    [HSXViews] and [HSXHead], and even those are reachable executions
    with observations assembled over their final state (HS-F260).

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol HSConverge HSXObs HSXViews HSXHead HSXLife.
From FvHttp Require RHccI XOne XOneView XOneDec XOneH1B.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
From FvHttp Require Import HSXLife.

Set Default Goal Selector "!".

Local Notation xrow := (span * option nat * XOneH1B.hv)%type.

(** ** Finding the write a take came from

    [XOneH1B.srcof] matches on the interval, so where the intervals are
    distinct it finds the row at the take's own index.  Filed (HS-F261)
    as the conditional correctness of the interval-as-identity
    construction: it says what [srcof] returns *given* that the written
    intervals are distinct.  Whether an HF execution's records have that
    property is a separate question, not answered here. *)

Lemma src_of_nodup (rows : list xrow) j x :
  NoDup (map XOneH1B.bsp rows) -> nth_error rows j = Some x ->
  XOneH1B.srcof rows (XOneH1B.bsp x) = Some (0, j).
Proof.
  intros Nd Ej.
  assert (I : In (XOneH1B.bsp x) (map XOneH1B.bsp rows))
    by (apply in_map; exact (nth_error_In _ _ Ej)).
  destruct (HSXObs.src_of_in rows _ I) as (j' & y & Es & Ey & Esp).
  rewrite Es. do 2 f_equal.
  assert (Lj : j' < length (map XOneH1B.bsp rows)).
  { rewrite map_length. apply nth_error_Some. intros N. rewrite N in Ey. discriminate Ey. }
  refine (proj1 (NoDup_nth_error _) Nd j' j Lj _).
  rewrite (map_nth_error _ _ _ Ey), (map_nth_error _ _ _ Ej), Esp. reflexivity.
Qed.

(** ** A direction in which every message written was read in full *)

Definition NormalDir (b : XOneH1B.bdir) : Prop :=
  XOneH1B.bp b = None /\ XOneH1B.bwc b = true /\ XOneH1B.brc b = true /\
  XOneH1B.br b = XOneH1B.bw b /\ NoDup (map XOneH1B.bsp (XOneH1B.bw b)).

Lemma normal_dir_rows (b : XOneH1B.bdir) : NormalDir b ->
  XOne.r (XOneH1B.xdir b) =
  map (fun p => XOne.Rd (fst p) (XOneH1B.bkey (snd p)) (Some (0, fst p)) (XOneH1B.bval (snd p)))
      (XOne.indexed (XOneH1B.bw b)).
Proof.
  intros (Ep & _ & _ & Eb & Nd). cbn [XOneH1B.xdir XOne.r]. rewrite Ep, Eb, app_nil_r.
  apply map_ext_in. intros p Ip. destruct p as (pn, px).
  pose proof (XOne.indexed_nth _ _ _ Ip) as En. cbn [fst snd].
  rewrite (src_of_nodup (XOneH1B.bw b) pn px Nd En). reflexivity.
Qed.

Lemma normal_dir_writes (b : XOneH1B.bdir) :
  XOne.w (XOneH1B.xdir b) =
  map (fun p => XOne.Wr (0, fst p) (XOneH1B.bkey (snd p)) (XOneH1B.bval (snd p)))
      (XOne.indexed (XOneH1B.bw b)).
Proof. reflexivity. Qed.

Theorem normal_dir_noconflict (b : XOneH1B.bdir) :
  NormalDir b -> ~ XOne.DirConflict XOneH1B.hok (XOneH1B.xdir b).
Proof.
  intros N. pose proof N as (Ep & _ & _ & _ & Nd).
  pose proof (normal_dir_rows b N) as Er.
  intros [(x & y & Ix & Iy & Es & Ek) | [(x & y & Ix & Iy & Es & Ek & Nk) |
          [(x & y & i & Ix & Iy & Ep' & Ea & Eb) | [(_ & x & i & Ix & Es & Ni) | (_ & x & Ix & Es & _)]]]].
  - rewrite Er in Ix. apply in_map_iff in Ix as (p & <- & Ip).
    rewrite normal_dir_writes in Iy. apply in_map_iff in Iy as (q & <- & Iq).
    destruct p as (pn, px). destruct q as (qn, qx).
    cbn [XOne.rs XOne.rk XOne.wi XOne.wk fst snd] in Es, Ek.
    injection Es as Ej. pose proof (XOne.indexed_nth _ _ _ Ip) as Ep1.
    pose proof (XOne.indexed_nth _ _ _ Iq) as Eq1. cbn [fst snd] in Ep1, Eq1.
    rewrite Ej in Ep1. rewrite Ep1 in Eq1. injection Eq1 as <-. exact (Ek eq_refl).
  - rewrite Er in Ix. apply in_map_iff in Ix as (p & <- & Ip).
    rewrite normal_dir_writes in Iy. apply in_map_iff in Iy as (q & <- & Iq).
    destruct p as (pn, px). destruct q as (qn, qx).
    cbn [XOne.rs XOne.rv XOne.wi XOne.wv fst snd] in Es, Nk.
    injection Es as Ej. pose proof (XOne.indexed_nth _ _ _ Ip) as Ep1.
    pose proof (XOne.indexed_nth _ _ _ Iq) as Eq1. cbn [fst snd] in Ep1, Eq1.
    rewrite Ej in Ep1. rewrite Ep1 in Eq1. injection Eq1 as <-.
    exact (Nk (XOneH1B.hok_refl _)).
  - rewrite Er in Ix, Iy. apply in_map_iff in Ix as (p & <- & Ip).
    apply in_map_iff in Iy as (q & <- & Iq).
    destruct p as (pn, px). destruct q as (qn, qx).
    cbn [XOne.rp XOne.rs fst snd] in Ep', Ea, Eb. rewrite <- Ea in Eb. injection Eb as <-.
    exact (Ep' eq_refl).
  - rewrite Er in Ix. apply in_map_iff in Ix as (p & <- & Ip).
    destruct p as (pn, px). cbn [XOne.rs fst snd] in Es. injection Es as <-. apply Ni.
    rewrite normal_dir_writes, map_map. cbn [XOne.wi].
    apply in_map_iff. exists (pn, px). split; [reflexivity|exact Ip].
  - rewrite Er in Ix. apply in_map_iff in Ix as (p & <- & Ip).
    destruct p as (pn, px). cbn [XOne.rs fst snd] in Es. discriminate Es.
Qed.

Theorem normal_dir_no_boundary (b : XOneH1B.bdir) :
  NormalDir b -> ~ XOneH1B.Boundary b.
Proof.
  intros (Ep & _ & _ & Eb & _) (_ & [(x & Ix & Nx) | (p & Ep' & _)]).
  - apply Nx. rewrite Eb in Ix. apply in_map. exact Ix.
  - rewrite Ep in Ep'. discriminate Ep'.
Qed.

Theorem normal_dir_no_overlap (b : XOneH1B.bdir) :
  NormalDir b -> ~ XOneH1B.Overlap b.
Proof. intros (Ep & _) (p & x & Ep' & _). rewrite Ep in Ep'. discriminate Ep'. Qed.

(** Every written instance has a take of its own. *)
Theorem normal_dir_taken (b : XOneH1B.bdir) y :
  NormalDir b -> In y (XOne.w (XOneH1B.xdir b)) ->
  exists x, In x (XOne.r (XOneH1B.xdir b)) /\ XOne.rs x = Some (XOne.wi y).
Proof.
  intros N Iy. rewrite (normal_dir_rows b N).
  rewrite normal_dir_writes in Iy. apply in_map_iff in Iy as (p & <- & Ip).
  exists (XOne.Rd (fst p) (XOneH1B.bkey (snd p)) (Some (0, fst p)) (XOneH1B.bval (snd p))).
  split; [apply in_map_iff; exists p; split; [reflexivity|exact Ip]|reflexivity].
Qed.

(** A row of the write table is also a take, with its own key and view. *)
Lemma normal_dir_take_of (b : XOneH1B.bdir) x :
  NormalDir b -> In x (XOneH1B.bw b) ->
  exists y, In y (XOne.r (XOneH1B.xdir b)) /\ XOne.rk y = XOneH1B.bkey x /\ XOne.rv y = XOneH1B.bval x.
Proof.
  intros N Ix. apply In_nth_error in Ix as (j & Ej).
  exists (XOne.Rd j (XOneH1B.bkey x) (Some (0, j)) (XOneH1B.bval x)).
  split; [|split; reflexivity].
  rewrite (normal_dir_rows b N). apply in_map_iff. exists (j, x).
  split; [reflexivity|]. apply HSXObs.in_indexed. exact Ej.
Qed.

Lemma normal_dir_keys (b : XOneH1B.bdir) :
  NormalDir b -> XOne.rkeys (XOneH1B.xdir b) = XOne.wkeys (XOneH1B.xdir b).
Proof.
  intros N. unfold XOne.rkeys, XOne.wkeys.
  rewrite (normal_dir_rows b N), normal_dir_writes, !map_map. reflexivity.
Qed.

Lemma normal_dir_sourced (b : XOneH1B.bdir) : NormalDir b -> XOne.Sourced (XOneH1B.xdir b).
Proof.
  intros N x Ix. rewrite (normal_dir_rows b N) in Ix.
  apply in_map_iff in Ix as (p & <- & _). cbn [XOne.rs]. discriminate.
Qed.

Lemma normal_dir_traced (b : XOneH1B.bdir) : NormalDir b -> XOne.Traced (XOneH1B.xdir b).
Proof.
  intros N x i Ix Es. rewrite (normal_dir_rows b N) in Ix.
  apply in_map_iff in Ix as (p & <- & Ip). destruct p as (pn, px).
  cbn [XOne.rs fst snd] in Es. injection Es as <-.
  rewrite normal_dir_writes, map_map. cbn [XOne.wi].
  apply in_map_iff. exists (pn, px). split; [reflexivity|exact Ip].
Qed.

Lemma normal_dir_full (b : XOneH1B.bdir) :
  NormalDir b -> (forall x, In x (XOneH1B.bw b) -> XOneH1B.hfull (XOneH1B.bval x)) ->
  XOne.Full XOneH1B.hfull (XOneH1B.xdir b).
Proof.
  intros N Hf. split.
  - intros y Iy. rewrite normal_dir_writes in Iy. apply in_map_iff in Iy as (p & <- & Ip).
    destruct p as (pn, px). cbn [XOne.wv fst snd].
    apply Hf. exact (XOne.indexed_in _ _ _ Ip).
  - intros x Ix. rewrite (normal_dir_rows b N) in Ix. apply in_map_iff in Ix as (p & <- & Ip).
    destruct p as (pn, px). cbn [XOne.rv fst snd].
    apply Hf. exact (XOne.indexed_in _ _ _ Ip).
Qed.

(** ** A connection in which nothing was left open *)

Definition AllEnded (l : list (nat * XOne.st)) : Prop :=
  forall p, In p l -> snd p = XOne.Ended.

Definition Covers (l : list (nat * XOne.st)) (ks : list nat) : Prop :=
  forall k, In k ks -> exists s, XOne.lookup l k = Some s.

Lemma all_ended_closed (l : list (nat * XOne.st)) ks :
  AllEnded l -> Covers l ks -> XOne.Closed l ks.
Proof.
  intros Ha Hc k Ik. destruct (Hc k Ik) as (s & Es).
  exists s. split; [exact Es|].
  assert (Eq : s = XOne.Ended) by exact (Ha (k, s) (XOne.lookup_in l k s Es)).
  rewrite Eq. reflexivity.
Qed.

Lemma all_ended_no_endconflict (wl rl : list (nat * XOne.st)) :
  AllEnded wl -> ~ XOne.EndConflict wl rl.
Proof.
  intros Ha (k & s & _ & Ew & Ns). apply Ns.
  exact (Ha (k, s) (XOne.lookup_in wl k s Ew)).
Qed.

(** The applicable domain, stated plainly (SD-II V-12): the condition
    that no two response rows carry one key covers an exchange whose
    only response is its final one.  It does NOT cover an exchange with
    a 100-continue or a 103, which has several rows under one key; what
    the candidate should say about those is V-12, left to v0.2. *)
Definition NormalObs (o : XOneH1B.hobs) : Prop :=
  let ks := XOne.wkeys (XOne.rqs (XOneH1B.xone o)) in
  NormalDir (XOneH1B.hq o) /\ NormalDir (XOneH1B.hr o) /\ XOneH1B.hcomp o = [] /\
  XOneH1B.hpc o <> XOne.Mirrored /\ XOneH1B.hps o <> XOne.Mirrored /\
  incl (XOne.wkeys (XOne.rsp (XOneH1B.xone o))) ks /\
  (forall j1 j2 x1 x2 k, nth_error (XOneH1B.bw (XOneH1B.hr o)) j1 = Some x1 ->
     nth_error (XOneH1B.bw (XOneH1B.hr o)) j2 = Some x2 ->
     XOneH1B.bkey x1 = Some k -> XOneH1B.bkey x2 = Some k -> j1 = j2) /\
  AllEnded (XOneH1B.hcq o) /\ AllEnded (XOneH1B.hcr o) /\
  AllEnded (XOneH1B.hsq o) /\ AllEnded (XOneH1B.hsr o) /\
  Covers (XOneH1B.hcq o) ks /\ Covers (XOneH1B.hcr o) ks /\
  Covers (XOneH1B.hsq o) ks /\ Covers (XOneH1B.hsr o) ks /\
  (forall k s, XOne.lookup (XOneH1B.hcr o) k = Some s -> In k ks) /\
  (forall k, In k ks -> exists x, In x (XOneH1B.bw (XOneH1B.hr o)) /\
     XOneH1B.bkey x = Some k /\ XOneH1B.hfinal (XOneH1B.bval x) = true) /\
  (forall x, In x (XOneH1B.bw (XOneH1B.hq o)) -> XOneH1B.hfull (XOneH1B.bval x)) /\
  (forall x, In x (XOneH1B.bw (XOneH1B.hr o)) -> XOneH1B.hfull (XOneH1B.bval x)) /\
  (forall x, In x (XOneH1B.bw (XOneH1B.hr o)) -> XOneH1B.hmeth (XOneH1B.bval x)).

Theorem normal_no_conflict (o : XOneH1B.hobs) : NormalObs o -> ~ XOneH1B.HConflict o.
Proof.
  intros Nm. cbv zeta in Nm.
  destruct Nm as (Nq & Nr & Ecomp & _ & _ & Inc & Konce & Acq & _ & _ & Asr & _).
  intros ([C | [Bq | [Br | [Oq | [Or | Cc]]]]] & _).
  - destruct C as [Dq | [Dr | [Orp | [Ef | [Ec | Ec]]]]].
    + exact (normal_dir_noconflict _ Nq Dq).
    + exact (normal_dir_noconflict _ Nr Dr).
    + destruct Orp as [(_ & k & Ik & Nk) | (_ & k & Ik & Nk)].
      * apply Nk. cbn [XOneH1B.xone XOne.rqs] in Nk |- *.
        rewrite (normal_dir_keys _ Nq). exact (Inc k Ik).
      * apply Nk. cbn [XOneH1B.xone XOne.rsp] in Ik.
        rewrite (normal_dir_keys _ Nr) in Ik. exact (Inc k Ik).
    + destruct Ef as (x & y & k & Ix & Iy & Ep & Ekx & Eky & _ & _).
      cbn [XOneH1B.xone XOne.rsp] in Ix, Iy.
      rewrite (normal_dir_rows _ Nr) in Ix, Iy.
      apply in_map_iff in Ix as (p & <- & Ip). apply in_map_iff in Iy as (q & <- & Iq).
      destruct p as (pn, px). destruct q as (qn, qx).
      cbn [XOne.rp XOne.rk fst snd] in Ep, Ekx, Eky.
      pose proof (XOne.indexed_nth _ _ _ Ip) as E1. pose proof (XOne.indexed_nth _ _ _ Iq) as E2.
      cbn [fst snd] in E1, E2.
      pose proof (Konce pn qn px qx k E1 E2 Ekx Eky) as ->. exact (Ep eq_refl).
    + exact (all_ended_no_endconflict _ _ Acq Ec).
    + exact (all_ended_no_endconflict _ _ Asr Ec).
  - exact (normal_dir_no_boundary _ Nq Bq).
  - exact (normal_dir_no_boundary _ Nr Br).
  - exact (normal_dir_no_overlap _ Nq Oq).
  - exact (normal_dir_no_overlap _ Nr Or).
  - destruct Cc as (c & Ic & _). rewrite Ecomp in Ic. destruct Ic.
Qed.

Theorem normal_complete (o : XOneH1B.hobs) : NormalObs o -> XOneH1B.HComplete o.
Proof.
  intros Nm. cbv zeta in Nm.
  destruct Nm as (Nq & Nr & Ecomp & Epc & Eps & Inc & Konce & Acq & Acr & Asq & Asr &
                  Ccq & Ccr & Csq & Csr & Dcr & Fin & Fq & Fr & Mr).
  split; [|split].
  - split; [split; [exact Epc|exact Eps]|].
    split; [split; [exact (proj1 (proj2 Nq))|exact (proj1 (proj2 (proj2 Nq)))]|].
    split; [split; [exact (proj1 (proj2 Nr))|exact (proj1 (proj2 (proj2 Nr)))]|].
    split; [exact (normal_dir_sourced _ Nq)|].
    split; [exact (normal_dir_sourced _ Nr)|].
    split; [exact (normal_dir_traced _ Nq)|].
    split; [exact (normal_dir_traced _ Nr)|].
    split; [exact (normal_dir_full _ Nq Fq)|exact (normal_dir_full _ Nr Fr)].
  - split.
    + intros y Iy _. cbn [XOneH1B.xone XOne.rsp] in Iy.
      rewrite normal_dir_writes in Iy. apply in_map_iff in Iy as (p & <- & Ip).
      destruct p as (pn, px). cbn [XOne.wv fst snd].
      apply Mr. exact (XOne.indexed_in _ _ _ Ip).
    + intros x Ix _. cbn [XOneH1B.xone XOne.rsp] in Ix.
      rewrite (normal_dir_rows _ Nr) in Ix. apply in_map_iff in Ix as (p & <- & Ip).
      destruct p as (pn, px). cbn [XOne.rv fst snd].
      apply Mr. exact (XOne.indexed_in _ _ _ Ip).
  - unfold XOneH1B.HFinished. cbv zeta.
    split; [exact (all_ended_closed _ _ Acq Ccq)|].
    split; [exact (all_ended_closed _ _ Acr Ccr)|].
    split.
    { intros k Ik. left. split.
      - cbn [XOneH1B.xone XOne.rqs]. rewrite (normal_dir_keys _ Nq). exact Ik.
      - split.
        + apply (all_ended_closed _ _ Asq). intros j [<-|[]]. exact (Csq k Ik).
        + apply (all_ended_closed _ _ Asr). intros j [<-|[]]. exact (Csr k Ik). }
    split.
    { unfold XOneH1B.TakenQ. cbv zeta. intros y Iy. left. exact (normal_dir_taken _ y Nq Iy). }
    split.
    { unfold XOneH1B.TakenR. cbv zeta. intros y Iy. left. exact (normal_dir_taken _ y Nr Iy). }
    split.
    { intros k Ek. cbn [XOneH1B.xone XOne.cr] in Ek.
      destruct (Fin k (Dcr k XOne.Ended Ek)) as (x & Ix & Ekx & Efx).
      destruct (normal_dir_take_of _ x Nr Ix) as (y & Iy & Eky & Evy).
      exists y. split; [exact Iy|]. split; [rewrite Eky; exact Ekx|rewrite Evy; exact Efx]. }
    split; [exact (proj1 Nq)|exact (proj1 Nr)].
Qed.

(** ** The general theorem

    It holds of exchanges whose only response is the final one.  An
    exchange carrying a 1xx has several response rows under one key and
    so does not satisfy [NormalObs] (SD-II V-12); a connection-level
    response other than the one terminal 408 the clause excuses is
    likewise outside it (SD-II V-13, verdict unchanged). *)

Theorem normal_safe (o : XOneH1B.hobs) : XOneH1B.HWF o -> NormalObs o -> XOneH1B.HSafe o.
Proof.
  intros W Nm. split; [exact W|].
  split; [exact (normal_no_conflict o Nm)|exact (normal_complete o Nm)].
Qed.

Theorem normal_not_viol (o : XOneH1B.hobs) : NormalObs o -> ~ XOneH1B.HViol o.
Proof. intros Nm (_ & C). exact (normal_no_conflict o Nm C). Qed.

Theorem normal_not_gap (o : XOneH1B.hobs) : NormalObs o -> ~ XOneH1B.HGap o.
Proof. intros Nm (_ & _ & Nc). exact (Nc (normal_complete o Nm)). Qed.

(** ** The domain is not empty

    One exchange, with HF's own records for its views: the request view
    of [HSOne.qvf] and the response view [HSXViews.rsp_hv_known] built
    from the 200 of [HFDuplexEx.ok3_r].  The two tables of each
    direction are the same table, which is what a completed exchange
    looks like once both sides agree on it.

    What this does not do is derive that shape from a run: that both
    sides' tables agree is exactly the two-sided agreement HS-VI-B has
    to prove from [HSJoint.conn_read_at], and until then the instance
    only witnesses that [NormalObs] is satisfiable, not that a normal HF
    execution satisfies it. *)

Definition one_dirq (cx : HFTargetUri.inbound) (g : request -> nat) : XOneH1B.bdir :=
  XOneH1B.BDir [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq))] [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq))] None true true.

Definition one_dirr : XOneH1B.bdir :=
  XOneH1B.BDir [(sp200, Some 0, rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false)]
               [(sp200, Some 0, rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false)] None true true.

Definition one_obs (cx : HFTargetUri.inbound) (g : request -> nat) : XOneH1B.hobs :=
  XOneH1B.HObs (one_dirq cx g) one_dirr [] [(0, XOne.Ended)] [(0, XOne.Ended)]
               [(0, XOne.Ended)] [(0, XOne.Ended)] XOne.FromHF XOne.FromHF false.

Lemma one_dirq_normal cx g : NormalDir (one_dirq cx g).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  cbn [XOneH1B.bw one_dirq map XOneH1B.bsp fst snd].
  apply NoDup_cons; [intros []|apply NoDup_nil].
Qed.

Lemma one_dirr_normal : NormalDir one_dirr.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  cbn [XOneH1B.bw one_dirr map XOneH1B.bsp fst snd].
  apply NoDup_cons; [intros []|apply NoDup_nil].
Qed.

Lemma one_obs_wf cx g : XOneH1B.HWF (one_obs cx g).
Proof.
  split; [|split].
  - apply (xobs_wf_crit _ 1 1); reflexivity.
  - split; [|split].
    + apply seq_one. vm_compute. lia.
    + apply seq_one. vm_compute. lia.
    + intros p E. discriminate E.
  - split; [|split].
    + apply seq_one. vm_compute. lia.
    + apply seq_one. vm_compute. lia.
    + intros p E. discriminate E.
Qed.

Lemma one_obs_keys cx g : XOne.wkeys (XOne.rqs (XOneH1B.xone (one_obs cx g))) = [0].
Proof. reflexivity. Qed.

Theorem one_obs_normal cx g : HSOne.TargetDet cx gq -> NormalObs (one_obs cx g).
Proof.
  intros TD.
  assert (Qf : XOneH1B.hfull (XOneH1B.HQ (qvf cx g gq))).
  { apply hq_full. unfold qvf. apply HSQview.qv_full. exact TD. }
  assert (Rf : XOneH1B.hfull (rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false)).
  { apply rsp_hv_known_full. vm_compute. discriminate. }
  unfold NormalObs. cbv zeta. rewrite (one_obs_keys cx g).
  split; [exact (one_dirq_normal cx g)|].
  split; [exact one_dirr_normal|].
  split; [reflexivity|]. split; [discriminate|]. split; [discriminate|].
  split; [intros k Ik; exact Ik|].
  split.
  { intros j1 j2 x1 x2 k E1 E2 _ _.
    destruct j1 as [|j1]; [|destruct j1; discriminate E1].
    destruct j2 as [|j2]; [reflexivity|destruct j2; discriminate E2]. }
  split; [intros p [<-|[]]; reflexivity|].
  split; [intros p [<-|[]]; reflexivity|].
  split; [intros p [<-|[]]; reflexivity|].
  split; [intros p [<-|[]]; reflexivity|].
  split; [intros k [<-|[]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[]]; exists XOne.Ended; reflexivity|].
  split.
  { intros k s E. cbn [XOneH1B.hcr one_obs] in E. destruct k as [|k]; [left; reflexivity|].
    cbn [XOne.lookup] in E. destruct k; discriminate E. }
  split.
  { intros k [<-|[]].
    exists (sp200, Some 0, rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false).
    split; [left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity]. }
  split; [intros x [<-|[]]; exact Qf|].
  split; [intros x [<-|[]]; exact Rf|].
  intros x [<-|[]]. apply rsp_hv_known_meth.
Qed.

(** The satisfiability witness, not a witness of a real HF execution
    (HS-F261). *)
Theorem one_obs_safe cx g : HSOne.TargetDet cx gq -> XOneH1B.HSafe (one_obs cx g).
Proof. intros TD. exact (normal_safe _ (one_obs_wf cx g) (one_obs_normal cx g TD)). Qed.
