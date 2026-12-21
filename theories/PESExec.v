(** * PES-III-D1 (PES101-PES109): from the legal-request instance back
    to the original one

    PES101: in the streaming execution state the request type [R] occurs
    only in the validated request [l_q] of a front-end request record;
    no event carries an [R].  So the state of the instance at [RLg] (the
    requests [fin] produces, paired with their legality evidence) maps to
    a state at [R] by forgetting the evidence ([flr]), and nothing else
    changes.

    - PES102 [LRel], [RRel], [SRel], [ZRel]: the correspondence at each
      layer: request records related by [flr], every other component
      equal.  No safety property is part of it.
    - PES103 [finL_some], [finL_none]: every request the original
      instance validates is [fin]'s output, so it has legality evidence.
    - PES105 [lstep_sim], [rstep_sim], [sstep_sim], [zstep_sim]: every
      step of the original instance is matched by a step of the
      legal-request instance on the same event.
    - PES104, PES106 [zr_sim]: every reachable state of the original
      instance is related to a reachable state of the legal-request
      instance.
    - PES107 [safes_rel], [pes107]: [SafeS] moves along the
      correspondence, so it holds at every reachable state of the
      original instance with [PrefixC] only on legal requests.
    - PES108, PES109 [pes109]: the four conclusions of [ESFinal.es_final]
      on the original instance from [E2EContractsL], the contract record
      with [PrefixL] in place of [PrefixC].  The buffered path does not
      use [c_prefix]; the two at-most-once conclusions hold along every
      trace from every state without any contract
      ([ESE2EOnce.es_f01_buffered], [es_f01_streaming]).
      [contractsL_of]: the original record gives [E2EContractsL].

    Frozen definitions and theorems are used, not changed.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes CompStream ESStream ESStreamLife.
From FvHttp Require PESEntry.
Import ListNotations.

Section LifeSim.
Variables (X H R T B : Type).
Variable hv : X -> option H.
Variable fin : H -> bytes -> T -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable lim : H -> nat.
Variable bp : mreader B byte.
Variables (chk wh cl : bool).

(** The legal requests and [fin] with its legality evidence, as in
    [PESEntry]. *)
Definition RLg : Type := { q : R | Legal H R T fin q }.
Definition finL (h : H) (x : bytes) (t : T) : option RLg :=
  PESEntry.opt_sig (Legal H R T fin) (fin h x t) (fun q E => ex_intro _ h (ex_intro _ x (ex_intro _ t E))).
Definition TfL (q : RLg) : bytes := Tf (proj1_sig q).

Lemma opt_sig_none {A} (Pq : A -> Prop) (o : option A) Hq : o = None -> PESEntry.opt_sig Pq o Hq = None.
Proof. revert Hq. destruct o; intros Hq Eo; [discriminate Eo|reflexivity]. Qed.

Lemma finL_none h x t : fin h x t = None -> finL h x t = None.
Proof. apply opt_sig_none. Qed.

Lemma finL_some h x t q : fin h x t = Some q -> exists q', finL h x t = Some q' /\ proj1_sig q' = q.
Proof. apply PESEntry.opt_sig_ex. Qed.

Local Abbreviation lrR := (lr H R).
Local Abbreviation lrL := (lr H RLg).
Local Abbreviation lsR := (ls H R B).
Local Abbreviation lsL := (ls H RLg B).

(** PES102: the forgetful map on one request record. *)
Definition flr (r : lrL) : lrR :=
  LR H R (l_h H RLg r) (l_in H RLg r) (l_cv H RLg r) (l_wr H RLg r) (option_map (@proj1_sig R _) (l_q H RLg r))
     (l_fc H RLg r) (l_ab H RLg r) (l_c H RLg r).

(** PES102: the state correspondence: the same state but for the
    validated requests, which are forgotten. *)
Definition LRel (a : lsL) (c : lsR) : Prop :=
  (forall j, s_r H R B c j = option_map flr (s_r H RLg B a j)) /\
  s_gen H R B c = s_gen H RLg B a /\ s_ids H R B c = s_ids H RLg B a /\ s_clo H R B c = s_clo H RLg B a /\
  s_rd H R B c = s_rd H RLg B a /\ s_bc H R B c = s_bc H RLg B a.

Lemma lrel_init : LRel (ls0 H RLg B) (ls0 H R B).
Proof. repeat split. Qed.

Lemma lrel_setl a c i r r' : LRel a c -> r' = flr r -> LRel (setl H RLg B a i r) (setl H R B c i r').
Proof.
  intros (Hr & G & Ii & Cl & Rd & Bc) ->. split; [|exact (conj G (conj Ii (conj Cl (conj Rd Bc))))].
  intros j. cbn. unfold upd. destruct (Nat.eqb j i); [reflexivity|apply Hr].
Qed.

Lemma lrel_setids a c b g l : LRel a c -> LRel (setids H RLg B a b g l) (setids H R B c b g l).
Proof.
  destruct a, c. intros (Hr & G & Ii & Cl & Rd & Bc). cbn in *. subst.
  split; [exact Hr|]. repeat split.
Qed.

Lemma lrel_ids a c : LRel a c -> s_ids H R B c = s_ids H RLg B a.
Proof. intros (_ & _ & Ii & _). exact Ii. Qed.

Lemma lrel_kill a c i r r' : LRel a c -> r' = flr r -> LRel (kill H RLg B a i r) (kill H R B c i r').
Proof.
  intros Rl ->. unfold kill. cbn [flr l_wr l_c]. destruct (l_wr H RLg r) as [|w ws]; [destruct (l_c H RLg r) as [[b g]|]|].
  - rewrite (lrel_ids _ _ Rl). apply lrel_setids, lrel_setl; [exact Rl|reflexivity].
  - apply lrel_setl; [exact Rl|reflexivity].
  - apply lrel_setl; [exact Rl|reflexivity].
Qed.

Lemma lrel_lwr a c j : LRel a c -> lwr H R B c j = lwr H RLg B a j.
Proof. intros (Hr & _). unfold lwr. rewrite Hr. destruct (s_r H RLg B a j); reflexivity. Qed.

Lemma lrel_lstream a c b g : LRel a c -> lstream H R B c b g = lstream H RLg B a b g.
Proof.
  intros Rl. unfold lstream. rewrite (lrel_ids _ _ Rl). induction (s_ids H RLg B a b g) as [|j js IH]; [reflexivity|].
  cbn. rewrite (lrel_lwr _ _ _ Rl), IH. reflexivity.
Qed.

Lemma lrel_busy a c b g : LRel a c -> busy H R B cl c b g = busy H RLg B cl a b g.
Proof.
  intros Rl. pose proof Rl as (Hr & _). unfold busy. rewrite (lrel_ids _ _ Rl). induction (s_ids H RLg B a b g) as [|j js IH]; [reflexivity|].
  cbn. rewrite IH. unfold fcj, abj. rewrite Hr. destruct (s_r H RLg B a j); reflexivity.
Qed.

Local Abbreviation LSTEP_R := (lstep X H R T B hv fin Tf Tp iv lim bp chk wh cl).
Local Abbreviation LSTEP_L := (lstep X H RLg T B hv finL TfL Tp iv lim bp chk wh cl).

(** PES105, request side: every step of the original instance is matched
    by a step of the legal-request instance. *)
Theorem lstep_sim a c e c' : LRel a c -> LSTEP_R c e = Some c' -> exists a', LSTEP_L a e = Some a' /\ LRel a' c'.
Proof.
  intros Rl St. pose proof Rl as (Hr & G & Ii & Cl & Rd & Bc).
  destruct e as [i|i x|i d|i d|i t|i|i|i b|i n|i t|i|b|b g]; cbn [lstep] in St |- *.
  - rewrite Hr in St. destruct (s_r H RLg B a i); cbn in St; [discriminate St|]. injection St as <-.
    eexists; split; [reflexivity|]. apply lrel_setl; [exact Rl|reflexivity].
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[[h|] bi cv wr q fc ab cc]|]; cbn in St; try discriminate St.
    destruct (hv x) as [h|]; [|discriminate St]. destruct (negb chk || iv h []); [|discriminate St]. injection St as <-.
    eexists; split; [reflexivity|]. apply lrel_setl; [exact Rl|reflexivity].
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[[h|] bi cv wr [q|] [|] [|] cc]|]; cbn in St; try discriminate St.
    destruct (negb chk || iv h (bi ++ d)); [|discriminate St]. injection St as <-.
    eexists; split; [reflexivity|]. apply lrel_setl; [exact Rl|reflexivity].
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[[h|] bi cv wr [q|] [|] [|] cc]|]; cbn in St; try discriminate St.
    destruct (chk && negb (iv h (bi ++ d))); [|discriminate St]. injection St as <-.
    eexists; split; [reflexivity|]. apply lrel_kill; [exact Rl|reflexivity].
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[[h|] bi cv wr [q|] [|] [|] cc]|]; cbn in St; try discriminate St.
    destruct (fin h bi t) eqn:F; [discriminate St|]. injection St as <-. rewrite (finL_none _ _ _ F).
    eexists; split; [reflexivity|]. apply lrel_kill; [exact Rl|reflexivity].
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[[h|] bi cv wr q [|] [|] cc]|]; cbn in St; try discriminate St.
    injection St as <-. eexists; split; [reflexivity|]. apply lrel_kill; [exact Rl|reflexivity].
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[[h|] bi cv wr q [|] [|] cc]|]; cbn in St; try discriminate St.
    injection St as <-. eexists; split; [reflexivity|]. apply lrel_setl; [exact Rl|reflexivity].
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[[h|] bi cv wr q [|] [|] [cc|]]|]; cbn in St; try discriminate St.
    rewrite G, Cl, (lrel_busy _ _ _ _ Rl), Ii in St. destruct (s_clo H RLg B a b (s_gen H RLg B a b) || busy H RLg B cl a b (s_gen H RLg B a b));
      [discriminate St|]. injection St as <-. rewrite <- Ii, <- G.
    eexists; split; [reflexivity|]. rewrite G, Ii. apply lrel_setids, lrel_setl; [exact Rl|reflexivity].
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[[h|] bi cv wr q [|] [|] [[b g]|]]|]; cbn in St; try discriminate St.
    rewrite Cl in St. destruct q as [q|]; cbn in St.
    + destruct (negb (s_clo H RLg B a b g) && Nat.leb (length wr + n) (length cv) && (negb wh || true)); [|discriminate St].
      injection St as <-. eexists; split; [reflexivity|]. apply lrel_setl; [exact Rl|reflexivity].
    + destruct (negb (s_clo H RLg B a b g) && Nat.leb (length wr + n) (length cv) && (negb wh || Nat.leb (length wr + n) (lim h)));
        [|discriminate St].
      injection St as <-. eexists; split; [reflexivity|]. apply lrel_setl; [exact Rl|reflexivity].
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[[h|] bi cv wr [q|] [|] [|] cc]|]; cbn in St; try discriminate St.
    destruct (fin h bi t) as [q|] eqn:F; [|discriminate St]. injection St as <-. destruct (finL_some _ _ _ _ F) as (q' & F' & Eq).
    rewrite F'. eexists; split; [reflexivity|]. apply lrel_setl; [exact Rl|]. subst q. reflexivity.
  - rewrite Hr in St. destruct (s_r H RLg B a i) as [[h bi cv wr [q|] [|] [|] [cc|]]|]; cbn in St; try discriminate St.
    unfold TfL. destruct (bytes_eqb wr (Tf (proj1_sig q))); [|discriminate St]. injection St as <-.
    eexists; split; [reflexivity|]. apply lrel_setl; [exact Rl|reflexivity].
  - injection St as <-. eexists; split; [reflexivity|]. rewrite G, Cl.
    exact (conj Hr (conj eq_refl (conj Ii (conj eq_refl (conj Rd Bc))))).
  - rewrite (lrel_lstream _ _ _ _ Rl), Rd in St. destruct (bp (skipn (s_rd H RLg B a b g) (lstream H RLg B a b g)));
      try discriminate St. injection St as <-. eexists; split; [reflexivity|]. rewrite Bc.
    exact (conj Hr (conj G (conj Ii (conj Cl (conj eq_refl eq_refl))))).
Qed.
End LifeSim.

From FvHttp Require Import ESStreamResp ESStreamRoute.

Section RespSim.
Variables (X H R T B P K : Type).
Variable hv : X -> option H.
Variable fin : H -> bytes -> T -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable lim : H -> nat.
Variable bp : mreader B byte.
Variable rf : B -> P.
Variable ef : bytes -> option P.
Variable keqb : K -> K -> bool.

Local Abbreviation RLg := (RLg H R T fin).
Local Abbreviation LRel := (LRel H R T B fin).

Definition RRel (a : rst H RLg B P) (c : rst H R B P) : Prop :=
  LRel (r_l H RLg B P a) (r_l H R B P c) /\ r_rs H R B P c = r_rs H RLg B P a /\ r_er H R B P c = r_er H RLg B P a /\
  r_stop H R B P c = r_stop H RLg B P a /\ r_dv H R B P c = r_dv H RLg B P a /\ r_ed H R B P c = r_ed H RLg B P a.

Lemma rrel_init : RRel (rs0 H RLg B P) (rs0 H R B P).
Proof. split; [exact (lrel_init H R T B fin)|repeat split]. Qed.

Lemma rguard_rel a c e : RRel a c -> rguard X H R T B P c e = rguard X H RLg T B P a e.
Proof.
  intros ((Hr & G & Ii & _) & _ & _ & Sp & Dv & _). destruct e; cbn [rguard]; try reflexivity.
  - rewrite G, Sp, Dv, Ii. reflexivity.
  - rewrite Hr. destruct (s_r H RLg B (r_l H RLg B P a) i) as [r|]; cbn; [|reflexivity]. rewrite Sp. reflexivity.
  - rewrite Sp. reflexivity.
Qed.

Local Abbreviation RSTEP_R := (rstep X H R T B P hv fin Tf Tp iv lim bp rf ef).
Local Abbreviation RSTEP_L := (rstep X H RLg T B P hv (finL H R T fin) (TfL H R T fin Tf) Tp iv lim bp rf ef).

Ltac rclose := unfold RRel; cbn [r_l r_rs r_er r_stop r_dv r_ed]; repeat split; try assumption; try congruence.

Theorem rstep_sim a c e c' : RRel a c -> RSTEP_R c e = Some c' -> exists a', RSTEP_L a e = Some a' /\ RRel a' c'.
Proof.
  intros Rl St. pose proof Rl as (Ll & Rs & Er & Sp & Dv & Ed). pose proof Ll as (Hr & G & Ii & Cl & Rd & Bc).
  destruct e as [e|b g|b g|b g|b g]; cbn [rstep] in St |- *.
  - rewrite (rguard_rel _ _ e Rl) in St. destruct (rguard X H RLg T B P a e); [|discriminate St].
    destruct (lstep X H R T B hv fin Tf Tp iv lim bp true true true (r_l H R B P c) e) as [l'|] eqn:L; [|discriminate St].
    injection St as <-. destruct (lstep_sim X H R T B hv fin Tf Tp iv lim bp true true true _ _ e l' Ll L) as (a' & La & Ra).
    rewrite La. eexists; split; [reflexivity|]. exact (conj Ra (conj Rs (conj Er (conj Sp (conj Dv Ed))))).
  - rewrite Cl, Bc, Rs in St. destruct (s_clo H RLg B (r_l H RLg B P a) b g); [discriminate St|].
    destruct (nth_error (s_bc H RLg B (r_l H RLg B P a) b g) (length (r_rs H RLg B P a b g))) as [((m & u) & v)|]; [|discriminate St].
    injection St as <-. eexists; split; [reflexivity|]. rclose.
  - rewrite Cl, Sp, Rs, Bc, Rd, (lrel_lstream H R T B fin _ _ b g Ll) in St.
    destruct (s_clo H RLg B (r_l H RLg B P a) b g || r_stop H RLg B P a b g ||
              negb (Nat.eqb (length (r_rs H RLg B P a b g)) (length (s_bc H RLg B (r_l H RLg B P a) b g)))); [discriminate St|].
    destruct (ef (skipn (s_rd H RLg B (r_l H RLg B P a) b g) (lstream H RLg B (r_l H RLg B P a) b g))) as [pp|]; [|discriminate St].
    injection St as <-. eexists; split; [reflexivity|]. rclose.
  - rewrite Cl, Dv, Rs in St. destruct (s_clo H RLg B (r_l H RLg B P a) b g || negb (Nat.ltb (r_dv H RLg B P a b g) (length (r_rs H RLg B P a b g))));
      [discriminate St|]. injection St as <-. eexists; split; [reflexivity|]. rclose.
  - rewrite Er in St. destruct (r_er H RLg B P a b g); [|discriminate St]. rewrite Cl, Ed in St.
    destruct (s_clo H RLg B (r_l H RLg B P a) b g || r_ed H RLg B P a b g); [discriminate St|]. injection St as <-.
    eexists; split; [reflexivity|]. rclose.
Qed.

Definition SRel (a : srs H RLg B P K) (c : srs H R B P K) : Prop :=
  RRel (sr H RLg B P K a) (sr H R B P K c) /\ sm H R B P K c = sm H RLg B P K a /\ sfc H R B P K c = sfc H RLg B P K a /\
  sfe H R B P K c = sfe H RLg B P K a /\ sfw H R B P K c = sfw H RLg B P K a.

Lemma srel_init : SRel (sr0 H RLg B P K) (sr0 H R B P K).
Proof. split; [exact rrel_init|repeat split]. Qed.

Lemma selig_rel la lc j : LRel la lc -> selig H R B lc j = selig H RLg B la j.
Proof. intros (Hr & _). unfold selig. rewrite Hr. destruct (s_r H RLg B la j); reflexivity. Qed.

Local Abbreviation SSTEP_R := (sstep X H R T B P K hv fin Tf Tp iv lim bp rf ef keqb).
Local Abbreviation SSTEP_L := (sstep X H RLg T B P K hv (finL H R T fin) (TfL H R T fin Tf) Tp iv lim bp rf ef keqb).

Ltac sclose := unfold SRel; cbn [sr sm sfc sfe sfw]; split; [assumption|repeat split; congruence].

Theorem sstep_sim a c e c' : SRel a c -> SSTEP_R c e = Some c' -> exists a', SSTEP_L a e = Some a' /\ SRel a' c'.
Proof.
  intros Sl St. pose proof Sl as (Rl & Sm & Fc & Fe & Fw). pose proof Rl as (Ll & Rs & Er & Sp & Dv & Ed).
  pose proof Ll as (Hr & G & Ii & Cl & Rd & Bc).
  destruct e as [i x|e|b g|b g]; cbn [sstep] in St |- *.
  - rewrite Sm in St. destruct ((match look K (sm H RLg B P K a) i with None => true | Some _ => false end) &&
      negb (existsb (fun a0 => keqb (snd a0) x) (sm H RLg B P K a))); [|discriminate St].
    destruct (rstep X H R T B P hv fin Tf Tp iv lim bp rf ef (sr H R B P K c) (RL X T (LStart X T i))) as [s'|] eqn:Rs'; [|discriminate St].
    injection St as <-. destruct (rstep_sim _ _ _ s' Rl Rs') as (a' & Ra & Rr). rewrite Ra.
    eexists; split; [reflexivity|]. sclose.
  - destruct (is_start X T e); [discriminate St|].
    destruct (rstep X H R T B P hv fin Tf Tp iv lim bp rf ef (sr H R B P K c) e) as [s'|] eqn:Rs'; [|discriminate St].
    injection St as <-. destruct (rstep_sim _ _ _ s' Rl Rs') as (a' & Ra & Rr). rewrite Ra.
    eexists; split; [reflexivity|]. sclose.
  - rewrite Fc, Dv, Rs, Ii, Sm in St.
    destruct (Nat.ltb (sfc H RLg B P K a b g) (r_dv H RLg B P (sr H RLg B P K a) b g)); [|discriminate St].
    destruct (nth_error (r_rs H RLg B P (sr H RLg B P K a) b g) (sfc H RLg B P K a b g)) as [pp|]; [|discriminate St].
    destruct (nth_error (s_ids H RLg B (r_l H RLg B P (sr H RLg B P K a)) b g) (sfc H RLg B P K a b g)) as [j|]; [|discriminate St].
    destruct (ESStreamRoute.look K (sm H RLg B P K a) j) as [y|]; [|discriminate St].
    rewrite (selig_rel _ _ j Ll) in St. injection St as <-. eexists; split; [reflexivity|]. sclose.
  - rewrite Ed, Fe, Er, Ii, Bc, Sm in St.
    destruct (r_ed H RLg B P (sr H RLg B P K a) b g && negb (sfe H RLg B P K a b g)); [|discriminate St].
    destruct (r_er H RLg B P (sr H RLg B P K a) b g) as [pp|]; [|discriminate St].
    destruct (nth_error (s_ids H RLg B (r_l H RLg B P (sr H RLg B P K a)) b g) (length (s_bc H RLg B (r_l H RLg B P (sr H RLg B P K a)) b g))) as [j|];
      [|discriminate St].
    destruct (ESStreamRoute.look K (sm H RLg B P K a) j) as [y|]; [|discriminate St].
    rewrite (selig_rel _ _ j Ll) in St. injection St as <-. eexists; split; [reflexivity|]. sclose.
Qed.
End RespSim.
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

Section ZSim.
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
Variables (H R B P : Type).
Variable hv : list field -> option H.
Variable sfin : H -> bytes -> list field -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable slim : H -> nat.
Variable bp : mreader B byte.
Variable rf : B -> P.
Variable ef : bytes -> option P.
Variable rof : P -> Response.response.
Variable Sy : Ex -> D -> Prop.
Variables (hd : R -> H) (bd : R -> bytes) (Obs : R -> B -> Prop) (hm : H -> bytes).

Local Abbreviation RLg := (RLg H R (list field) sfin).
Local Abbreviation sfinL := (finL H R (list field) sfin).
Local Abbreviation TfL := (TfL H R (list field) sfin Tf).
Local Abbreviation SRel := (SRel H R (list field) B P key sfin).
Local Abbreviation flr := (flr H R (list field) sfin).

(** PES102: the joint states correspond when the front ends do and the
    rest is equal. *)
Definition ZRel (a : @zst Q D E Ex H RLg B P) (c : @zst Q D E Ex H R B P) : Prop :=
  SRel (@zw Q D E Ex H RLg B P a) (@zw Q D E Ex H R B P c) /\ @zb Q D E Ex H R B P c = @zb Q D E Ex H RLg B P a /\
  @zrt Q D E Ex H R B P c = @zrt Q D E Ex H RLg B P a /\ @zen Q D E Ex H R B P c = @zen Q D E Ex H RLg B P a.

Lemma sR_rel a c j : SRel a c -> sR H R B P c j = option_map flr (sR H RLg B P a j).
Proof. intros ((Ll & _) & _). exact (proj1 Ll j). Qed.

Lemma zguard_rel b a c e : SRel a c -> @zguard Q D E H R B P b c e = @zguard Q D E H RLg B P b a e.
Proof.
  intros Sl. pose proof Sl as (_ & Sm & _). unfold zguard, zqs. rewrite Sm.
  destruct e as [i x|e|b0 g0|b0 g0]; try reflexivity. destruct e as [e|b0 g0|b0 g0|b0 g0|b0 g0]; try reflexivity.
  destruct e; try reflexivity; rewrite (sR_rel _ _ _ Sl); destruct (sR H RLg B P a _); reflexivity.
Qed.

Lemma zalive_rel a c x : SRel a c -> zalive H R B P c x = zalive H RLg B P a x.
Proof.
  intros Sl. pose proof Sl as ((Ll & _) & Sm & _). unfold zalive. rewrite Sm.
  generalize (ESStreamRoute.sm H RLg B P key a) as l. induction l as [|y ys IH]; [reflexivity|]. cbn [existsb].
  rewrite IH, (selig_rel H R (list field) B sfin _ _ _ Ll). reflexivity.
Qed.

Local Abbreviation ZSTEP_R := (@zstep Q D E lim d0 dec info qd0 qdec p W2 Ex enc H R B P hv sfin Tf Tp iv slim bp rf ef rof).
Local Abbreviation ZSTEP_L := (@zstep Q D E lim d0 dec info qd0 qdec p W2 Ex enc H RLg B P hv sfinL TfL Tp iv slim bp rf ef rof).

(** PES105: one joint step of the original instance is matched by one
    of the legal-request instance, with the same event. *)
Theorem zstep_sim a c e c' : ZRel a c -> ZSTEP_R c e = Some c' -> exists a', ZSTEP_L a e = Some a' /\ ZRel a' c'.
Proof.
  intros Zl St. pose proof Zl as (Sl & Zb & Zr & Zn). pose proof Sl as (Rl & Sm & Fc & Fe & Fw).
  destruct e as [e0|e0|]; cbn [zstep] in St |- *.
  - rewrite Zb in St. destruct (is_xsend e0); [discriminate St|].
    destruct (ESBi.bstep lim d0 dec info qd0 qdec p W2 (@zb Q D E Ex H RLg B P a) e0) as [(b' & l)|]; [|discriminate St].
    injection St as <-. eexists; split; [reflexivity|]. unfold ZRel; cbn. rewrite Zr, Zn. exact (conj Sl (conj eq_refl (conj eq_refl eq_refl))).
  - rewrite Zb, (zguard_rel _ _ _ e0 Sl) in St. destruct (@zguard Q D E H RLg B P (@zb Q D E Ex H RLg B P a) (@zw Q D E Ex H RLg B P a) e0);
      [|discriminate St].
    destruct (sstep (list field) H R (list field) B P key hv sfin Tf Tp iv slim bp rf ef keyeq (@zw Q D E Ex H R B P c) e0) as [W'|] eqn:Ss;
      [|discriminate St].
    injection St as <-. destruct (sstep_sim (list field) H R (list field) B P key hv sfin Tf Tp iv slim bp rf ef keyeq _ _ e0 W' Sl Ss) as (a' & Sa & Sr).
    rewrite Sa. eexists; split; [reflexivity|]. unfold ZRel; cbn. rewrite Zr, Zn. exact (conj Sr (conj eq_refl (conj eq_refl eq_refl))).
  - rewrite Fw, Zr in St.
    destruct (nth_error (ESStreamRoute.sfw H RLg B P key (@zw Q D E Ex H RLg B P a)) (length (@zrt Q D E Ex H RLg B P a))) as [(((x & r) & f) & el)|];
      [|discriminate St].
    rewrite (zalive_rel _ _ x Sl), Zb, Zn in St.
    destruct (el && zalive H RLg B P (@zw Q D E Ex H RLg B P a) x && ESXRoute.elig (@zb Q D E Ex H RLg B P a) x && gen_ok (@zb Q D E Ex H RLg B P a) x).
    + destruct (qmeth_at p (bqs (@zb Q D E Ex H RLg B P a)) x) as [m|].
      * destruct (pframes p Ex enc (ksid x) (@zen Q D E Ex H RLg B P a (kslot x) (kgen x)) m true (rof r)) as [(e' & F)|].
        -- destruct (ESBi.brun lim d0 dec info qd0 qdec p W2 (@zb Q D E Ex H RLg B P a) (sends (kslot x) F)) as [(b' & l)|]; [|discriminate St].
           injection St as <-. eexists; split; [reflexivity|]. cbn. exact (conj Sl (conj eq_refl (conj eq_refl eq_refl))).
        -- injection St as <-. eexists; split; [reflexivity|]. cbn. exact (conj Sl (conj eq_refl (conj eq_refl eq_refl))).
      * injection St as <-. eexists; split; [reflexivity|]. cbn. exact (conj Sl (conj eq_refl (conj eq_refl eq_refl))).
    + injection St as <-. eexists; split; [reflexivity|]. cbn. exact (conj Sl (conj eq_refl (conj eq_refl eq_refl))).
Qed.

Local Abbreviation ZR_R := (@ZR Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 H R B P hv sfin Tf Tp iv slim bp rf ef rof).
Local Abbreviation ZR_L := (@ZR Q D E lim d0 dec info qd0 qdec p W2 Ex enc en0 H RLg B P hv sfinL TfL Tp iv slim bp rf ef rof).

(** PES104, PES106: every reachable state of the original instance is
    the image of a reachable state of the legal-request instance. *)
Theorem zr_sim c : ZR_R c -> exists a, ZR_L a /\ ZRel a c.
Proof.
  induction 1 as [c (Iw & Ib & Ir & In)|c e c' _ (a & Ha & Rl) St].
  - exists (ZS Ex H RLg B P (sr0 H RLg B P key) (@zb Q D E Ex H R B P c) (@zrt Q D E Ex H R B P c) (@zen Q D E Ex H R B P c)).
    split.
    + apply ZR0. split; [reflexivity|]. split; [exact Ib|]. split; [exact Ir|exact In].
    + split; [cbn; rewrite Iw; exact (srel_init H R (list field) B P key sfin)|]. split; [reflexivity|]. split; reflexivity.
  - destruct (zstep_sim a c e c' Rl St) as (a' & Sa & Ra). exists a'. split; [eapply ZRS; [exact Ha|exact Sa]|exact Ra].
Qed.

(** PES107: [SafeS] moves along the correspondence.  Only the request
    integrity relation [reqi_s] reads a request record, and only its head
    and body, which the map keeps. *)
Lemma e2e_mono {Org : Type} b pl en (orig orig' : key -> Org -> Prop) (reqi reqi' : Org -> bytes -> Prop)
    (ans ans' : key -> Org -> bytes -> list Response.response -> Response.response -> bool -> Prop) (commit commit' : Org -> Prop) :
  (forall x o, orig' x o <-> orig x o) -> (forall o mt, reqi o mt -> reqi' o mt) ->
  (forall x o mt ins r k, ans' x o mt ins r k <-> ans x o mt ins r k) -> (forall o, commit' o <-> commit o) ->
  @EndToEndSafe Q D E Ex Org lim d0 dec info qd0 qdec p W2 en0 Sy b pl en orig reqi ans commit ->
  @EndToEndSafe Q D E Ex Org lim d0 dec info qd0 qdec p W2 en0 Sy b pl en orig' reqi' ans' commit'.
Proof.
  intros Ho Hq Ha Hc [Dl Iso]. split; [|exact Iso]. intros e2 s' l x mt M S2 Br.
  destruct (Dl e2 s' l x mt M S2 Br) as (o & ins & r & k & [[O1 O2] [Q1 Q2] Rp As On [K1 K2]]).
  exists o, ins, r, k. split.
  - split; [apply Ho, O1|]. intros o' O'. apply O2, Ho, O'.
  - split; [apply Hq, Q1|exact Q2].
  - exact Rp.
  - apply Ha, As.
  - intros o' mt' ins' r' k' A'. apply On, Ha, A'.
  - split; [intros Kt Cm; apply (K1 Kt), Hc, Cm|intros Kf; apply Hc, K2, Kf].
Qed.

Theorem safes_rel a c : ZRel a c ->
  @SafeS Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy H RLg B P hm rof a ->
  @SafeS Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy H R B P hm rof c.
Proof.
  intros Zl Sa. pose proof Zl as (Sl & Zb & Zr & Zn). pose proof Sl as (Rl & Sm & Fc & Fe & Fw). pose proof Rl as (Ll & _).
  pose proof Ll as (Hr & G & Ii & Cl & Rd & Bc).
  unfold SafeS in *. rewrite Zb, Zr, Zn. revert Sa. apply e2e_mono.
  - intros x o. unfold orig_s. rewrite Sm. reflexivity.
  - intros j mt (rq & h & x & y & E1 & E2 & E3 & E4 & E5 & E6 & E7). exists (flr rq), h, x, y.
    rewrite (sR_rel (@zw Q D E Ex H RLg B P a) (@zw Q D E Ex H R B P c) j Sl), E1.
    split; [reflexivity|]. split; [exact E2|]. split; [exact E3|]. rewrite Sm, Zb. split; [exact E4|]. split; [exact E5|].
    split; [exact E6|exact E7].
  - intros x o mt ins r k. unfold ans_s. rewrite Zr, Fw, Sm. reflexivity.
  - intros o. unfold commit_s. rewrite Ii, Bc. reflexivity.
Qed.

(** The streaming contracts, moved from [R] to the legal requests. *)
Definition hdL (q : RLg) : H := hd (proj1_sig q).
Definition bdL (q : RLg) : bytes := bd (proj1_sig q).
Definition ObsL (q : RLg) (m : B) : Prop := Obs (proj1_sig q) m.

Lemma finL_some_inv h x t q : sfinL h x t = Some q -> sfin h x t = Some (proj1_sig q).
Proof. apply PESEntry.opt_sig_some. Qed.

Lemma legalL q : Legal H RLg (list field) sfinL q -> Legal H R (list field) sfin (proj1_sig q).
Proof. intros (h & x & t & F). exists h, x, t. exact (finL_some_inv _ _ _ _ F). Qed.

Lemma prefixc_L : PESStream.PrefixL H R (list field) hd bd sfin Tf Tp -> PrefixC H RLg hdL bdL TfL Tp.
Proof. intros Pl [q Lq] x Px. exact (Pl q x Lq Px). Qed.

Lemma finc_L : FinC H R (list field) hd bd sfin -> FinC H RLg (list field) hdL bdL sfinL.
Proof. intros Fc h x t q F. exact (Fc h x t _ (finL_some_inv _ _ _ _ F)). Qed.

Lemma ivsound_L : IVSound H R (list field) sfin iv -> IVSound H RLg (list field) sfinL iv.
Proof.
  intros Iv h x I. destruct (Iv h x I) as (x' & t & q & Px & F). destruct (finL_some H R (list field) sfin h x' t q F) as (q' & F' & _).
  exists x', t, q'. split; [exact Px|exact F'].
Qed.

Lemma limc_L : LimC H R (list field) sfin Tf slim -> LimC H RLg (list field) sfinL TfL slim.
Proof. intros Lc h x t q F. exact (Lc h x t _ (finL_some_inv _ _ _ _ F)). Qed.

Lemma faith_L : Faith H R (list field) B sfin Tf bp Obs -> Faith H RLg (list field) B sfinL TfL bp ObsL.
Proof. intros (F0 & F1). split; [exact F0|]. intros q y m r cc Lq A. exact (F1 _ y m r cc (legalL q Lq) A). Qed.

(** PES107: [SafeS] at every reachable state of the original instance,
    with [PrefixC] only on legal requests. *)
Theorem pes107
  (sy_init : Sy en0 d0)
  (sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d')
  (Mo : Mono H Tp) (Pl : PESStream.PrefixL H R (list field) hd bd sfin Tf Tp) (Fc : FinC H R (list field) hd bd sfin)
  (Iv : IVSound H R (list field) sfin iv) (Lc : LimC H R (list field) sfin Tf slim)
  (Fa : Faith H R (list field) B sfin Tf bp Obs) (St : Stab B bp) (EfC : ef [] = None)
  (HvC : forall fs h, hv fs = Some h -> hmeth p fs = Some (hm h)) (Hinfo : forall fs, info fs = info_st fs) c :
  ZR_R c -> @SafeS Q D E lim d0 dec info qd0 qdec p W2 Ex en0 Sy H R B P hm rof c.
Proof.
  intros Hc. destruct (zr_sim c Hc) as (a & Ha & Rl). apply (safes_rel a c Rl).
  exact (es350_streaming lim d0 dec info qd0 qdec p W2 Ex enc en0 Sy sy_init sy_step H RLg B P hv hdL bdL sfinL TfL Tp iv slim bp ObsL rf ef
           Mo (prefixc_L Pl) (finc_L Fc) (ivsound_L Iv) (limc_L Lc) (faith_L Fa) St EfC hm HvC rof Hinfo a Ha).
Qed.
End ZSim.

From FvHttp Require Import ESE2E ESE2EBody ESE2EOnce.

Section ExecFinal.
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



(** PES109: the contract record of [ESE2E.E2EContracts] with [c_prefix]
    on legal requests only. *)
Record E2EContractsL : Prop := {
  cl_sy_init : Sy en0 d0;
  cl_sy_step : forall e d fs, Sy e d -> exists d', dec d (snd (enc e fs)) = Some (d', fs) /\ Sy (fst (enc e fs)) d';
  cl_info : forall fs, info fs = info_st fs;
  cl_faithful : faithful_tr wb view Rv Pw mr;
  cl_stable : accept_stable mr;
  cl_online : RdOnline Rsp Bb Ctx ser wok cls rd eqv;
  cl_ctx : forall q l, Rv q (view (fwd l)) -> qctx q = lctx l;
  cl_mono : Mono H Tp;
  cl_prefixL : PESStream.PrefixL H R (list field) hd bd sfin Tf Tp;
  cl_fin : FinC H R (list field) hd bd sfin;
  cl_iv : IVSound H R (list field) sfin iv;
  cl_lim : LimC H R (list field) sfin Tf slim;
  cl_faith : Faith H R (list field) B sfin Tf bp Obs;
  cl_stab : Stab B bp;
  cl_ef : ef [] = None;
  cl_hv : forall fs h, hv fs = Some h -> hmeth p fs = Some (hm h) }.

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

(** PES109: the four conclusions of [ESFinal.es_final], on the original
    instance, with [PrefixC] only on legal requests.  The buffered path
    and the two at-most-once conclusions do not use [c_prefix]; the
    streaming path's [SafeS] comes through the legal-request instance
    ([pes107]). *)
Theorem pes109 (Cs : E2EContractsL) :
  (forall Y, YRx Y -> SafeBx Y) /\ (forall Z, ZRx Z -> SafeSx Z) /\
  (forall Y L Y' x, Tr yrsx yevx YStepx ylabx Y L Y' -> dcount x L <= 1) /\
  (forall Z L Z' x, Tr zstx zev ZStx zlabx Z L Z' -> dcount x L <= 1).
Proof.
  destruct Cs as [Si Ss Hi Hf Hs On Hcx Mo Pl Fc Iv Lc Fa Sb Ef Hv]. split; [|split; [|split]].
  - intros Y Hy. exact (es350_buffered lim d0 dec info qd0 qdec p W2 t A Wr Qv Q' wb view Rv Pw mr fwd N Rsp fin Bb Ctx ser wok cls rd eqv qctx lctx
      Hf Hs On Hcx rofb Ex enc en0 Sy Si Ss Hi Y Hy).
  - intros Z Hz. exact (pes107 lim d0 dec info qd0 qdec p W2 Ex enc en0 H R B P hv sfin Tf Tp iv slim bp rf ef rofs Sy hd bd Obs hm
      Si Ss Mo Pl Fc Iv Lc Fa Sb Ef Hv Hi Z Hz).
  - intros Y L Y' x T. exact (proj1 (@es_f01_buffered Q D E lim d0 dec info qd0 qdec p W2 t A Wr Q' wb Pw mr fwd Rsp fin Bb Ctx ser wok cls rd qctx lctx rofb Ex enc Y L Y' x T)).
  - intros Z L Z' x T. exact (proj1 (@es_f01_streaming Q D E lim d0 dec info qd0 qdec p W2 Ex enc H R B P hv sfin Tf Tp iv slim bp rf ef rofs Z L Z' x T)).
Qed.

(** The original record gives the legal-domain one. *)
Lemma contractsL_of (Cs : E2EContracts d0 dec info p Ex enc en0 Sy A Wr Qv Q' wb view Rv Pw mr fwd Rsp Bb Ctx ser wok cls rd eqv qctx lctx
                           H R B P hv hd bd sfin Tf Tp iv slim bp Obs ef hm) : E2EContractsL.
Proof.
  destruct Cs as [Si Ss Hi Hf Hs On Hcx Mo Pc Fc Iv Lc Fa Sb Ef Hv].
  exact (Build_E2EContractsL Si Ss Hi Hf Hs On Hcx Mo (PESStream.prefixc_l H R (list field) hd bd sfin Tf Tp Pc) Fc Iv Lc Fa Sb Ef Hv).
Qed.
End ExecFinal.
