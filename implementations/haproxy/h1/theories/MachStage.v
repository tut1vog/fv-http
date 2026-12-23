(** * IV102, IV108, IV109: the label machine as HAProxy's header and trailer stages

    [mach_head]: what a call of the header stage gives, read from a run of
    the label machine ([WRES], the C function by [H1Main.body_ok]) that
    starts at [H1_MSG_RQBEFORE] with the flags of a request.  [mach_tlr]:
    the same for a trailer section.  [mach_ok]: both meet [StagesOk], so
    the theorems of [HapObs] on finished runs hold of them (MachObs.v).
    [mach_total], [mach_fun]: they give one result on
    every buffer.  [body_head]: under the premises of [body_ok] the C code
    from that label reaches an exit that a machine result [f] describes,
    and the stage's result is the projection of [f].

    There are two steps between the C function and the stage's result:
      C code --(1)--> [f : fres] --(2)--> [proj_head P X f = Some r].
    (1) is what the C proof gives ([FPOST ... f]).  (2) is a definition.
    Its [P] stands for the checks after the parser (H8f), which can turn a
    finished parse into an error or drop the body, and its [X] for the
    buffer at the return: that the C memory holds it is [MachBuf.body_fields]
    (H8k7).  [P] is not tied to the C code.  So the state, the flags and the length of [r] are the C function's under
    [VGo] only, and the position of an error is the C function's
    [h1m->err_pos] when [f] is an [FErr], and [P]'s after [VErr].

    No reference parser, profile or connection model is loaded, and
    [cand_stages] (bridge/) is not used.

    What is still a parameter:
    - the parsers of field values ([m_cc]) with [ccs_wf], [ccs_len] and
      [ccs_bits] (H8k1);
    - the checks after [h1_headers_to_hdr_list] ([mpost]: the version, the
      Transfer-Encoding and method checks, CONNECT without a body): any
      function of the start line, the fields, the flags and the length
      (H8f);
    What is read, not proved:
    - [next_st]: that [H1_MSG_DATA] with [H1_MF_CLEN] is a counted body
      and without it the end of the message (H8k4);
    - that a call on an empty buffer waits, that a call starts from
      [RqBefore] at offset 0 with these flags (H8k2);
    - the trailer section's ending [tlast] and its flags (H8k2).
    A call that resumes after a wait is MachInc.v (H8k5). *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From Stdlib Require Strings.Byte.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach Lbl RqBase RqRun MachH HdBase MachC HdCBase HdC UriM MachL Locs LastBase LastTac
  HdRunM HdRun H1Run Epi H1Main MachExt MachRun MachSim.
From HapFV Require HapOct HapState.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Octets *)
Definition o2b (b : Init.Byte.byte) : byte := Byte.repr (Z.of_N (Strings.Byte.to_N b)).
Definition b2o (b : byte) : Init.Byte.byte :=
  match Strings.Byte.of_N (Z.to_N (Byte.unsigned b)) with Some o => o | None => Init.Byte.x00 end.
Lemma b2o_o2b b : b2o (o2b b) = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma o2b_b2o b : o2b (b2o b) = b.
Proof.
  unfold o2b, b2o. pose proof (Byte.unsigned_range b) as R. change Byte.modulus with 256 in R.
  destruct (Strings.Byte.of_N (Z.to_N (Byte.unsigned b))) as [o|] eqn:E.
  - apply Strings.Byte.to_of_N in E. rewrite E, Z2N.id by lia. apply Byte.repr_unsigned.
  - apply Strings.Byte.of_N_None_iff in E. lia.
Qed.
Lemma o2b_b2o_map l : map o2b (map b2o l) = l.
Proof. rewrite map_map, <- (map_id l) at 1. rewrite map_map. rewrite <- (map_id l) at 2. apply map_ext. exact o2b_b2o. Qed.

(** ** The flags at the start of a call *)

(** [H1_MF_NO_PHDR | H1_MF_CLEAN_CONN_HDR] after [h1m_init_req], and
    [H1_MF_NO_PHDR | H1_MF_HDRS_ONLY] for trailers. *)
Definition FL0 : int := Int.repr 5120.
Definition TFL0 : int := Int.repr 3072.
(** [HTTP_HRD_UNTRUSTED_DEFAULT] *)
Definition RULES : int := Int.repr 65074.

(** [H1_MF_RESTART_MASK]: what a parse that starts over keeps of
    [h1m->flags].  Besides the bits that no parser writes these are
    [H1_MF_CONN_CLO] and [H1_MF_CONN_KAL] ([CARRY]).  [fl_ok]: flags with
    which a parse of a request can start, the first time or again. *)
Definition RMASK : int := Int.repr 31852.
Definition CARRY : int := Int.repr 96.
Definition fl_ok (f : int) : Prop := Int.and f RMASK = f /\ keep 31756 f FL0.
Lemma fl_ok0 : fl_ok FL0.
Proof. split; reflexivity. Qed.
Lemma fl_iand f k : fl_ok f -> Int.and (Int.repr 31756) (Int.repr k) = Int.repr k -> iand f k = iand FL0 k.
Proof. intros [_ H]. exact (keep_iand _ _ _ _ H). Qed.
Lemma fl_iand0 f k : fl_ok f -> Int.and RMASK (Int.repr k) = Int.zero -> iand f k = false.
Proof. intros [H _] E. unfold iand. rewrite <- H, Int.and_assoc, E, Int.and_zero. reflexivity. Qed.
(** The flags after [restart]. *)
Lemma fl_restart f f0 : fl_ok f0 -> keep 31756 f f0 -> fl_ok (Int.and f RMASK).
Proof.
  intros [_ H0] H. split; [rewrite Int.and_assoc, Int.and_idem; reflexivity|].
  unfold keep in *. rewrite Int.and_assoc. change (Int.and RMASK (Int.repr 31756)) with (Int.repr 31756). congruence.
Qed.

Definition rq0 (fl fo fx : int) : rq := mkRq 0 0 0 0 0 (mkSl 0 0 0 0 0 0 None) fl fo fx.
Definition ts0 (fo fx : int) : hs := mkHs 0 0 0 0 0 0 16 TFL0 fo fx (-1) [] Int64.zero Int64.zero.

(** The number of header slots, the parsers of field values, and, at the
    start of a parse, [h1m->flags] ([FL0] the first time) and the counters
    of [http_hdng_chk]. *)
Record mcfg := MCfg { m_hnum : int; m_cc : ccs; m_fl : int; m_fo : int; m_fx : int }.
Record mcfg_ok (g : mcfg) : Prop := { mo_wf : ccs_wf (m_cc g); mo_len : ccs_len (m_cc g); mo_bits : ccs_bits (m_cc g); mo_fl : fl_ok (m_fl g) }.

Section RUNS.
Variable g : mcfg.
Local Notation hnum := (m_hnum g).
Local Notation cc := (m_cc g).
Local Notation Z0' := Int64.zero.
Local Notation S0 := (rq0 (m_fl g) (m_fo g) (m_fx g)).
Local Notation T0 := (ts0 (m_fo g) (m_fx g)).

(** The run of a header call, and what the buffer holds after it (the
    values of Connection and Upgrade are rewritten in place). *)
Definition HW (x : list byte) (n1 n2 : nat) : fres := WRES x hnum Int.zero Z0' Z0' RULES cc n1 n2 RqBefore S0.
Definition WBUF (x : list byte) (n1 n2 : nat) : list byte := WX x hnum Int.zero Z0' Z0' RULES cc n1 n2 RqBefore S0.

Definition nosl : sls := mkSl 0 0 0 0 0 0 None.
Definition TW (x : list byte) (n : nat) : fres :=
  match hrun hnum (Int.repr 29) RULES 0 cc n HdrFirst' x T0 with
  | (LastLf', s', X') => lres_f nosl 0 (tlast RULES hnum X' s')
  | r => hres_f nosl r
  end.
Definition TBUF (x : list byte) (n : nat) : list byte := snd (hrun hnum (Int.repr 29) RULES 0 cc n HdrFirst' x T0).

Hypothesis OK : mcfg_ok g.
Local Notation Hwf := (mo_wf g OK).
Local Notation Hlen := (mo_len g OK).
Local Notation Hbits := (mo_bits g OK).
Local Notation Hfl := (mo_fl g OK).

Lemma inv0 x : 0 < nb x -> INV x RqBefore S0 /\ INV2 x RqBefore S0.
Proof. intros H. unfold INV, INV2, WF, rq0. cbn. repeat split; lia. Qed.

Lemma tinv0 x : 0 < nb x -> HINV 0 hnum HdrFirst' x T0.
Proof.
  intros H. pose proof (Int.unsigned_range hnum). cbn [HINV]. unfold hcom, WFH, ts0. cbn [hpi hsol hcol hsov heol hhc hst hidx hl length].
  repeat match goal with |- _ /\ _ => split end; try lia; try (left; reflexivity). intros [|i] ? ? ? ? E; discriminate E.
Qed.

Lemma hsof_inv x s1 : INV2 x HdrFirst s1 -> HINV (sk s1) hnum HdrFirst' x (hs_of Z0' Z0' s1).
Proof.
  intros (Hc & Hmk & Hu & Hw). pose proof (Int.unsigned_range hnum). cbn [HINV]. unfold hcom, WFH, WF, hs_of in *.
  cbn [hpi hsol hcol hsov heol hhc hst hidx hl length]. unfold nb in *.
  repeat match goal with |- _ /\ _ => split end; try lia; try (left; reflexivity). intros [|i] ? ? ? ? E; discriminate E.
Qed.

(** *** Flags on the request line *)
Lemma rstep_bits x L s : keep 32367 (flags (snd (rstep x hnum RULES L s))) (flags s).
Proof.
  assert (O : keep 32367 (Int.or (flags s) (Int.repr 16)) (flags s)) by (apply keep_or; reflexivity).
  destruct L; cbv [rstep rqline_eol rquri2 eat]; cbv zeta; cases_if;
    cbn [fst snd flags set_pi set_st set_sol set_flags set_hd set_sl]; first [exact O|reflexivity].
Qed.
Lemma mrun_bits x n L s : keep 32367 (flags (snd (mrun x hnum RULES n L s))) (flags s).
Proof.
  revert L s. induction n as [|n IH]; intros L s; cbn [mrun]; [reflexivity|]. destruct (term L); [reflexivity|].
  pose proof (rstep_bits x L s) as B. destruct (rstep x hnum RULES L s) as [L' s']. exact (keep_trans _ _ _ _ (IH L' s') B).
Qed.

Lemma hsof_finv x n : let s1 := snd (mrun x hnum RULES n RqBefore S0) in
  finv (hs_of Z0' Z0' s1) /\ iand (flags s1) 8 = false /\ iand (flags s1) 2052 = false.
Proof.
  cbv zeta. pose proof (mrun_bits x n RqBefore S0) as B. cbn [rq0 flags] in B. set (f := flags _) in *.
  split; [|split; [rewrite (keep_iand _ 8 _ _ B eq_refl); exact (fl_iand _ 8 Hfl eq_refl)|rewrite (keep_iand _ 2052 _ _ B eq_refl); exact (fl_iand _ 2052 Hfl eq_refl)]].
  unfold finv, te_link, hs_of. cbn [hflags hcl hbl]. fold f. rewrite (keep_iand _ 2 _ _ B eq_refl), (fl_iand0 _ 2 Hfl eq_refl). split; [intros K; discriminate K|auto].
Qed.

(** *** A finished run *)

(** What the ending of a header section gives. *)
Definition fgood (N : Z) (f : fres) : Prop :=
  match f with
  | FDone st p fl cl bl _ _ _ => 0 < p <= N /\ cl = bl /\
      ((st = 26 /\ iand fl 2 = true /\ iand fl 1 = false /\ cl = Z0') \/ (st = 27 /\ iand fl 2 = false /\ (iand fl 1 = false -> cl = Z0')))
  | _ => True
  end.

Lemma ldone_good s1 X st s' tbl l k :
  ldone (hset_pi s1 (hpi s1 + 1)) (LDone st s' tbl) -> Byte.signed (nth (Z.to_nat (hpi s1)) X Byte.zero) = 10 ->
  0 <= hpi s1 -> finv s1 -> fgood (nb X) (lres_f l k (LDone st s' tbl)).
Proof.
  intros (D1 & D2 & D3 & D4 & D5) Hb H0 (I1 & I2 & I3). cbn [hpi hcl hbl hflags hset_pi] in *. cbn [lres_f fgood].
  assert (Hlt : hpi s1 < nb X).
  { destruct (Z.lt_ge_cases (hpi s1) (nb X)) as [G|G]; [exact G|]. rewrite nth_overflow in Hb by (unfold nb in G; lia). discriminate Hb. }
  split; [lia|]. split; [congruence|]. destruct D5 as [(-> & E5 & E1 & E2)|(-> & E5 & Ef)].
  - left. rewrite D2. split; [reflexivity|]. split; [exact E2|]. split; [exact E1|]. apply I2.
    assert (Q : iand (hflags s') 1 = iand (hflags s1) 1) by (destruct D4 as [->| ->]; [reflexivity|apply iand_or_ne; reflexivity]). congruence.
  - right. rewrite Ef, D2. split; [reflexivity|]. split; [|exact I2].
    destruct (iand (hflags s1) 2) eqn:E; [|reflexivity]. rewrite (I1 E) in E5. discriminate.
Qed.

Lemma HW_good x n1 n2 : 0 < nb x -> fgood (nb x) (HW x n1 n2).
Proof.
  intros Hx. unfold HW, WRES. destruct (inv0 x Hx) as [I1 I2]. pose proof (mrun_inv x hnum RULES n1 _ _ I1 I2) as J. cbv zeta in J.
  pose proof (hsof_finv x n1) as F. cbv zeta in F. destruct (mrun x hnum RULES n1 RqBefore S0) as [L1 s1]. cbn [fst snd] in *.
  destruct F as (F & _ & _).
  destruct L1; try exact I.
  - pose proof (hsof_inv x s1 J) as H. pose proof (hrun_keep hnum Int.zero RULES (sk s1) cc Hwf Hlen n2 _ _ _ H) as (K & Kl).
    pose proof (hrun_bits hnum Int.zero RULES (sk s1) cc Hbits n2 HdrFirst' x (hs_of Z0' Z0' s1)) as (B & _). specialize (B F).
    destruct (hrun _ _ _ _ _ n2 _ x _) as [[L2 s2] X2]. cbn [fst snd] in *. destruct L2; try exact I.
    destruct (lstep cc RULES hnum (sl s1) X2 s2) as [L3 s3| |st s3 tbl] eqn:E; [destruct L3; exact I|exact I|].
    destruct (lstep_done _ _ _ _ _ _ _ _ _ E) as (D & Hb).
    replace (nb x) with (nb X2) by (unfold nb; lia). eapply ldone_good; [exact D|exact Hb| |exact B].
    cbn [HINV] in K. destruct K as (W & _). unfold WFH in W. lia.
  - destruct J as (_ & _ & _ & W). unfold WF in W.
    destruct (lstep cc RULES hnum (sl s1) x (hs_of Z0' Z0' s1)) as [L3 s3| |st s3 tbl] eqn:E; [destruct L3; exact I|exact I|].
    destruct (lstep_done _ _ _ _ _ _ _ _ _ E) as (D & Hb). eapply ldone_good; [exact D|exact Hb|cbn; lia|exact F].
Qed.

Lemma TW_good x n : 0 < nb x -> fgood (nb x) (TW x n).
Proof.
  intros Hx. unfold TW. pose proof (tinv0 x Hx) as H.
  pose proof (hrun_keep hnum (Int.repr 29) RULES 0 cc Hwf Hlen n _ _ _ H) as (K & Kl).
  pose proof (hrun_bits hnum (Int.repr 29) RULES 0 cc Hbits n HdrFirst' x T0) as (B & _).
  assert (F : finv T0) by (unfold finv, te_link; cbn; split; [intros E; discriminate E|auto]). specialize (B F).
  destruct (hrun _ _ _ _ _ n _ x _) as [[L2 s2] X2]. cbn [fst snd] in *. destruct L2; try exact I.
  destruct (tlast RULES hnum X2 s2) as [L3 s3| |st s3 tbl] eqn:E; [destruct L3; exact I|exact I|].
  destruct (tlast_done _ _ _ _ _ _ _ E) as (D & Hb).
  replace (nb x) with (nb X2) by (unfold nb; lia). eapply ldone_good; [exact D|exact Hb| |exact B].
  cbn [HINV] in K. destruct K as (W & _). unfold WFH in W. lia.
Qed.

(** It is the same whatever follows what it consumed. *)
Lemma HW_own c a n1 n2 st fl cl bl k tbl l : 0 < nb c ->
  HW (c ++ a) n1 n2 = FDone st (nb c) fl cl bl k tbl l ->
  exists Xc, length Xc = length c /\ forall b, HW (c ++ b) n1 n2 = FDone st (nb c) fl cl bl k tbl l /\ WBUF (c ++ b) n1 n2 = Xc ++ b.
Proof.
  intros Hc. unfold HW, WRES, WBUF, WX. destruct (inv0 c Hc) as [I1 I2].
  assert (Hp : forall (s1 : rq) s2 X st0 s3 tbl0, pi s1 <= hpi s2 -> lstep cc RULES hnum (sl s1) X s2 = LDone st0 s3 tbl0 -> hpi s3 = nb c ->
            pi s1 < nb c /\ hpi s2 < nb c).
  { intros s1 s2 X st0 s3 tbl0 M E P. destruct (lstep_done _ _ _ _ _ _ _ _ _ E) as ((D & _) & _). cbn [hpi hset_pi] in D. lia. }
  destruct (mrun (c ++ a) hnum RULES n1 RqBefore S0) as [L1 s1] eqn:E1.
  destruct L1; try discriminate.
  - (* a header section *)
    destruct (hrun _ _ _ _ _ n2 _ (c ++ a) _) as [[L2 s2] X2] eqn:E2. destruct L2; try discriminate.
    destruct (lstep cc RULES hnum (sl s1) X2 s2) as [L3 s3| |st3 s3 tbl3] eqn:E3; [destruct L3; discriminate|discriminate|].
    intros H. injection H as -> P <- <- <- <- <- <-.
    assert (Hx : 0 < nb (c ++ a)) by (rewrite nb_app; pose proof (nb_pos a); lia).
    destruct (inv0 _ Hx) as [J1 J2]. pose proof (mrun_inv _ hnum RULES n1 _ _ J1 J2) as J. rewrite E1 in J. cbn [fst snd] in J.
    pose proof (hrun_mono hnum Int.zero RULES (sk s1) cc Hwf Hlen n2 _ _ _ (hsof_inv _ _ J)) as M. rewrite E2 in M. specialize (M eq_refl). cbn [fst snd] in M.
    destruct (Hp _ _ _ _ _ _ M E3 P) as (P1 & P2).
    assert (R1 : mrun c hnum RULES n1 RqBefore S0 = (HdrFirst, s1)).
    { rewrite <- E1. symmetry. apply mrun_ext; [exact I1|]. left. rewrite E1. exact P1. }
    pose proof (mrun_inv c hnum RULES n1 _ _ I1 I2) as Jc. rewrite R1 in Jc. cbn [fst snd] in Jc.
    pose proof (hsof_inv _ _ Jc) as Hh.
    pose proof (hrun_ext hnum Int.zero RULES (sk s1) cc Hwf Hlen n2 a _ _ _ Hh) as X. rewrite E2 in X. specialize (X (or_introl (conj eq_refl P2))).
    destruct (hrun_keep hnum Int.zero RULES (sk s1) cc Hwf Hlen n2 _ _ _ Hh) as (K & Kl).
    destruct (hrun hnum Int.zero RULES (sk s1) cc n2 HdrFirst' c (hs_of Z0' Z0' s1)) as [[L2' s2'] Xc] eqn:Ec. cbn [fst snd] in *.
    injection X as <- <- ->. exists Xc. split; [exact Kl|]. intros b.
    rewrite (mrun_ext hnum RULES c b n1 _ _ I1) by (right; rewrite R1; discriminate). rewrite R1.
    rewrite (hrun_ext hnum Int.zero RULES (sk s1) cc Hwf Hlen n2 b _ _ _ Hh) by (right; rewrite Ec; discriminate). rewrite Ec. cbn [fst snd].
    split; [|reflexivity]. cbn [HINV] in K. destruct K as (W & _ & _ & C4). unfold WFH in W.
    destruct Jc as (_ & _ & Ju & Jw). unfold WF in Jw. assert (Nb : nb Xc = nb c) by (unfold nb; lia).
    assert (Q : forall z, lstep cc RULES hnum (sl s1) (Xc ++ z) s2 = lstep cc RULES hnum (sl s1) Xc s2) by (intros z; apply lstep_ext; [lia..|exact C4]).
    rewrite Q in E3. rewrite Q, E3. cbn [lres_f]. rewrite P. reflexivity.
  - (* HTTP/0.9 *)
    destruct (lstep cc RULES hnum (sl s1) (c ++ a) _) as [L3 s3| |st3 s3 tbl3] eqn:E3; [destruct L3; discriminate|discriminate|].
    intros H. injection H as -> P <- <- <- <- <- <-.
    destruct (Hp s1 (hs_of Z0' Z0' s1) _ _ _ _ (Z.le_refl _) E3 P) as (P1 & _).
    assert (R1 : mrun c hnum RULES n1 RqBefore S0 = (LastLf, s1)).
    { rewrite <- E1. symmetry. apply mrun_ext; [exact I1|]. left. rewrite E1. exact P1. }
    pose proof (mrun_inv c hnum RULES n1 _ _ I1 I2) as Jc. rewrite R1 in Jc. cbn [fst snd] in Jc.
    destruct Jc as (_ & _ & Ju & Jw). unfold WF in Jw.
    exists c. split; [reflexivity|]. intros b. rewrite (mrun_ext hnum RULES c b n1 _ _ I1) by (right; rewrite R1; discriminate). rewrite R1.
    split; [|reflexivity].
    assert (Q : forall z, lstep cc RULES hnum (sl s1) (c ++ z) (hs_of Z0' Z0' s1) = lstep cc RULES hnum (sl s1) c (hs_of Z0' Z0' s1)).
    { intros z. apply lstep_ext; [cbn [hs_of hpi]; lia|lia..|]. intros [|i] ? ? ? ? E; discriminate E. }
    rewrite Q in E3. rewrite Q, E3. cbn [lres_f]. rewrite P. reflexivity.
Qed.

Lemma TW_own c a n st fl cl bl k tbl l : 0 < nb c ->
  TW (c ++ a) n = FDone st (nb c) fl cl bl k tbl l ->
  exists Xc, length Xc = length c /\ forall b, TW (c ++ b) n = FDone st (nb c) fl cl bl k tbl l /\ TBUF (c ++ b) n = Xc ++ b.
Proof.
  intros Hc. unfold TW, TBUF. pose proof (tinv0 c Hc) as Hh.
  destruct (hrun _ _ _ _ _ n _ (c ++ a) _) as [[L2 s2] X2] eqn:E2. destruct L2; try discriminate.
  destruct (tlast RULES hnum X2 s2) as [L3 s3| |st3 s3 tbl3] eqn:E3; [destruct L3; discriminate|discriminate|].
  intros H. injection H as -> P <- <- <- <- <- <-.
  destruct (tlast_done _ _ _ _ _ _ _ E3) as ((D & _) & _). cbn [hpi hset_pi] in D.
  pose proof (hrun_ext hnum (Int.repr 29) RULES 0 cc Hwf Hlen n a _ _ _ Hh) as X. rewrite E2 in X. cbn [fst snd] in X.
  assert (Lt : hpi s2 < nb c) by lia. specialize (X (or_introl (conj eq_refl Lt))).
  destruct (hrun_keep hnum (Int.repr 29) RULES 0 cc Hwf Hlen n _ _ _ Hh) as (K & Kl).
  destruct (hrun hnum (Int.repr 29) RULES 0 cc n HdrFirst' c T0) as [[L2' s2'] Xc] eqn:Ec. cbn [fst snd] in *.
  injection X as <- <- ->. exists Xc. split; [exact Kl|]. intros b.
  rewrite (hrun_ext hnum (Int.repr 29) RULES 0 cc Hwf Hlen n b _ _ _ Hh) by (right; rewrite Ec; discriminate). rewrite Ec. cbn [fst snd].
  split; [|reflexivity]. cbn [HINV] in K. destruct K as (W & _). unfold WFH in W.
  assert (Q : forall z, tlast RULES hnum (Xc ++ z) s2 = tlast RULES hnum Xc s2) by (intros z; apply tlast_ext; lia).
  rewrite Q in E3. rewrite Q, E3. cbn [lres_f]. rewrite P. reflexivity.
Qed.

(** The rewriting keeps the length of the buffer. *)
Lemma WBUF_len x n1 n2 : 0 < nb x -> length (WBUF x n1 n2) = length x.
Proof.
  intros Hx. unfold WBUF, WX. destruct (inv0 x Hx) as [I1 I2]. pose proof (mrun_inv x hnum RULES n1 _ _ I1 I2) as J. cbv zeta in J.
  destruct (mrun x hnum RULES n1 RqBefore S0) as [L1 s1]. cbn [fst snd] in J. destruct L1; try reflexivity.
  exact (proj2 (hrun_keep hnum Int.zero RULES (sk s1) cc Hwf Hlen n2 _ _ _ (hsof_inv x s1 J))).
Qed.

(** *** One result, and always one *)
Lemma HW_term x n1 n2 : HW x n1 n2 <> FNone -> term (fst (mrun x hnum RULES n1 RqBefore S0)) = true.
Proof. unfold HW, WRES. destruct (mrun x hnum RULES n1 RqBefore S0) as [L1 s1]. destruct L1; intros H; try reflexivity; exfalso; apply H; reflexivity. Qed.

Lemma HW_det x n1 n2 m1 m2 : HW x n1 n2 <> FNone -> HW x m1 m2 <> FNone -> HW x n1 n2 = HW x m1 m2 /\ WBUF x n1 n2 = WBUF x m1 m2.
Proof.
  intros Hn Hm. pose proof (HW_term _ _ _ Hn) as Tn. pose proof (HW_term _ _ _ Hm) as Tm.
  assert (E : mrun x hnum RULES n1 RqBefore S0 = mrun x hnum RULES m1 RqBefore S0).
  { rewrite <- (mrun_more hnum RULES x n1 m1 _ _ Tn), <- (mrun_more hnum RULES x m1 n1 _ _ Tm). f_equal. lia. }
  unfold HW, WRES, WBUF, WX in *. rewrite E in *. destruct (mrun x hnum RULES m1 RqBefore S0) as [L1 s1]. destruct L1; auto.
  assert (St : forall n, match hrun hnum Int.zero RULES (sk s1) cc n HdrFirst' x (hs_of Z0' Z0' s1) with
     | (LastLf', s', X') => lres_f (sl s1) (sk s1) (lstep cc RULES hnum (sl s1) X' s') | r => hres_f (sl s1) r end <> FNone ->
     hstop (fst (fst (hrun hnum Int.zero RULES (sk s1) cc n HdrFirst' x (hs_of Z0' Z0' s1)))) = true).
  { intros n. destruct (hrun _ _ _ _ _ n _ x _) as [[L2 s2] X2]. destruct L2; intros H; try reflexivity; exfalso; apply H; reflexivity. }
  pose proof (St _ Hn) as Sn. pose proof (St _ Hm) as Sm.
  assert (E2 : hrun hnum Int.zero RULES (sk s1) cc n2 HdrFirst' x (hs_of Z0' Z0' s1) = hrun hnum Int.zero RULES (sk s1) cc m2 HdrFirst' x (hs_of Z0' Z0' s1)).
  { rewrite <- (hrun_more _ _ _ _ _ n2 m2 _ _ _ Sn), <- (hrun_more _ _ _ _ _ m2 n2 _ _ _ Sm). f_equal. lia. }
  rewrite E2. auto.
Qed.

Lemma TW_det x n m : TW x n <> FNone -> TW x m <> FNone -> TW x n = TW x m /\ TBUF x n = TBUF x m.
Proof.
  unfold TW, TBUF.
  assert (St : forall k, match hrun hnum (Int.repr 29) RULES 0 cc k HdrFirst' x T0 with
     | (LastLf', s', X') => lres_f nosl 0 (tlast RULES hnum X' s') | r => hres_f nosl r end <> FNone ->
     hstop (fst (fst (hrun hnum (Int.repr 29) RULES 0 cc k HdrFirst' x T0))) = true).
  { intros k. destruct (hrun _ _ _ _ _ k _ x _) as [[L2 s2] X2]. destruct L2; intros H; try reflexivity; exfalso; apply H; reflexivity. }
  intros Hn Hm. pose proof (St _ Hn) as Sn. pose proof (St _ Hm) as Sm.
  assert (E2 : hrun hnum (Int.repr 29) RULES 0 cc n HdrFirst' x T0 = hrun hnum (Int.repr 29) RULES 0 cc m HdrFirst' x T0).
  { rewrite <- (hrun_more _ _ _ _ _ n m _ _ _ Sn), <- (hrun_more _ _ _ _ _ m n _ _ _ Sm). f_equal. lia. }
  rewrite E2. auto.
Qed.

(** The request line ends. *)
Definition rrank (L : lbl) : Z :=
  match L with
  | RqBefore | RqBeforeCr => 9 | RqMeth => 8 | RqMethSp => 7 | RqUri | RqUri2 | RqUriSp => 6 | RqVer => 5
  | Req09Uri | Req09UriE | Req09Ver => 4 | RqLineEol => 3 | RqLineEnd => 2 | InvalidChar => 1 | _ => 0
  end.

Lemma rstep_down x L s : term L = false -> INV x L s -> iand (flags s) 1024 = true ->
  fst (rstep x hnum RULES L s) <> Unsup /\
  (term (fst (rstep x hnum RULES L s)) = false ->
   10 * (nb x - pi (snd (rstep x hnum RULES L s))) + rrank (fst (rstep x hnum RULES L s)) < 10 * (nb x - pi s) + rrank L).
Proof.
  intros HL [Hw _] Hf. unfold WF in Hw.
  assert (Hf2 : Int.eq (Int.and (flags s) (Int.repr 1024)) Int.zero = false) by (unfold iand in Hf; apply negb_true_iff; exact Hf).
  assert (Hf3 : Int.eq (Int.and (Int.or (flags s) (Int.repr 16)) (Int.repr 1024)) Int.zero = false).
  { pose proof (iand_or_ne (flags s) 16 1024 eq_refl) as E. unfold iand in E, Hf. rewrite Hf in E. apply negb_true_iff. exact E. }
  destruct L; try discriminate HL; cbv [rstep rqline_eol rquri2 eat]; cbv zeta; cbn [flags set_sl]; cases_if;
    cbn [fst snd pi set_pi set_st set_sol set_flags set_hd set_sl term rrank flags] in *; try congruence; (split; [discriminate|intros ?; try discriminate; lia]).
Qed.

Lemma mrun_total x : forall m L s, INV x L s -> L <> Unsup -> iand (flags s) 1024 = true -> 10 * (nb x - pi s) + rrank L < Z.of_nat m ->
  exists n, term (fst (mrun x hnum RULES n L s)) = true /\ fst (mrun x hnum RULES n L s) <> Unsup.
Proof.
  induction m as [|m IH]; intros L s HI Hu Hf Hm.
  - destruct (term L) eqn:Es; [exists O; auto|]. destruct HI as [W _]. unfold WF in W. destruct L; try discriminate Es; cbn [rrank] in Hm; lia.
  - destruct (term L) eqn:Es; [exists O; auto|]. destruct (rstep_down x L s Es HI Hf) as (N & D).
    pose proof (inv_step x hnum RULES L s Es HI) as HI'. cbv zeta in HI'. pose proof (rstep_bits x L s) as B.
    destruct (term (fst (rstep x hnum RULES L s))) eqn:Es'.
    + exists 1%nat. cbn [mrun]. rewrite Es. destruct (rstep x hnum RULES L s). auto.
    + destruct (IH _ _ (HI' eq_refl) N) as (n & K); [rewrite (keep_iand _ 1024 _ _ B eq_refl); exact Hf|specialize (D eq_refl); lia|].
      exists (S n). cbn [mrun]. rewrite Es. destruct (rstep x hnum RULES L s). exact K.
Qed.

Lemma HW_total x : 0 < nb x -> exists n1 n2, HW x n1 n2 <> FNone.
Proof.
  intros Hx. destruct (inv0 x Hx) as [I1 I2].
  destruct (mrun_total x (S (Z.to_nat (10 * (nb x - 0) + 9))) RqBefore S0 I1 ltac:(discriminate) (fl_iand _ 1024 Hfl eq_refl) ltac:(cbn [rq0 pi rrank]; lia)) as (n1 & T & N).
  pose proof (mrun_inv x hnum RULES n1 _ _ I1 I2) as J. pose proof (hsof_finv x n1) as F. cbv zeta in F, J.
  exists n1. unfold HW, WRES. destruct (mrun x hnum RULES n1 RqBefore S0) as [L1 s1]. cbn [fst snd] in *. destruct F as (F & F8 & F20).
  destruct L1; try discriminate T; try congruence; try (exists O; discriminate).
  - pose proof (hsof_inv _ _ J) as H.
    destruct (hrun_total hnum Int.zero RULES (sk s1) cc Hwf Hlen Hbits eq_refl eq_refl
                (S (Z.to_nat (8 * (nb x - hpi (hs_of Z0' Z0' s1)) + 2))) _ _ _ H ltac:(discriminate) F8) as (n2 & S1 & S2).
    { cbn [hrank]. destruct H as (W & _). unfold WFH in W. lia. }
    exists n2. pose proof (hrun_bits hnum Int.zero RULES (sk s1) cc Hbits n2 HdrFirst' x (hs_of Z0' Z0' s1)) as (_ & B).
    destruct (hrun _ _ _ _ _ n2 _ x _) as [[L2 s2] X2]. cbn [fst snd] in *. destruct L2; try discriminate S1; try congruence; try discriminate.
    pose proof (lstep_res cc RULES hnum (sl s1) eq_refl X2 s2) as R. rewrite (keep_iand _ 2052 _ _ B eq_refl) in R. specialize (R F20).
    destruct (lstep cc RULES hnum (sl s1) X2 s2) as [L3 s3| |] eqn:E; [|congruence|discriminate].
    destruct (lstep_out _ _ _ _ _ _ _ _ E) as [-> | ->]; discriminate.
  - exists O. pose proof (lstep_res cc RULES hnum (sl s1) eq_refl x (hs_of Z0' Z0' s1) F20) as R.
    destruct (lstep cc RULES hnum (sl s1) x _) as [L3 s3| |] eqn:E; [|congruence|discriminate].
    destruct (lstep_out _ _ _ _ _ _ _ _ E) as [-> | ->]; discriminate.
Qed.

Lemma TW_total x : 0 < nb x -> exists n, TW x n <> FNone.
Proof.
  intros Hx. pose proof (tinv0 x Hx) as H.
  destruct (hrun_total hnum (Int.repr 29) RULES 0 cc Hwf Hlen Hbits eq_refl eq_refl (S (Z.to_nat (8 * nb x + 2))) _ _ _ H ltac:(discriminate) eq_refl) as (n & S1 & S2).
  { cbn [hrank ts0 hpi]. lia. }
  exists n. unfold TW. destruct (hrun _ _ _ _ _ n _ x _) as [[L2 s2] X2]. cbn [fst snd] in *. destruct L2; try discriminate S1; try congruence; try discriminate.
  pose proof (tlast_res RULES hnum eq_refl X2 s2) as R.
  destruct (tlast RULES hnum X2 s2) as [L3 s3| |] eqn:E; [|congruence|discriminate].
  destruct (tlast_out _ _ _ _ _ _ E) as [-> | ->]; discriminate.
Qed.
End RUNS.

(** ** The stages *)
Import HapFV.HapState.

(** A part of the consumed octets. *)
Definition opart (c : list byte) (p l : Z) : HapFV.HapOct.octs := map b2o (MachC.sub c p l).

Definition efield (c : list byte) (e : ent) : list hfield :=
  match e with
  | EBuf (np, nl, vp, vl) => [(opart c np nl, opart c vp vl)]
  | EHost vp vl => [(map b2o s_host, opart c vp vl)]
  | ETerm _ => []
  end.
Definition efields (c : list byte) (tbl : list ent) : list hfield := flat_map (efield c) tbl.
Definition eline (c : list byte) (l : sls) : hline := HLine (opart c (mp l) (ml l)) (opart c (up l) (ul l)) (opart c (vp l) (vl l)).

(** What the checks after the header parser decide: go on as the flags
    say, go on without a body (CONNECT), or an error. *)
Inductive verdict := VGo | VNoBody | VErr (k pos : nat).
Record mpost := MPost {
  p_head : hline -> list hfield -> N -> N -> verdict;
  p_tlr : list hfield -> list hfield + nat
}.

Definition n_fl (fl : int) : N := Z.to_N (Int.unsigned fl).
Definition n_len (cl : int64) : N := Z.to_N (Int64.unsigned cl).
Definition next_st (st : Z) (fl : N) : hmst := if st =? 26 then MSize else if hflag F_CLEN fl then MData else MDone.

Section STAGES.
Variables (g : mcfg) (P : mpost).

Definition proj_head (X : list byte) (f : fres) : option headret :=
  match f with
  | FNone => None
  | FErr _ st p _ _ _ err _ => Some (if err then HrErr (Z.to_nat st) (Z.to_nat p) else HrWait (Z.to_nat st) (Z.to_nat p))
  | FDone st p fl cl _ _ tbl l =>
      let c := firstn (Z.to_nat p) X in
      let ln := eline c l in let fs := efields c tbl in
      Some (match P.(p_head) ln fs (n_fl fl) (n_len cl) with
            | VGo => HrDone (Z.to_nat p) (next_st st (n_fl fl)) (n_fl fl) (n_len cl) ln fs
            | VNoBody => HrDone (Z.to_nat p) MDone (N.ldiff (n_fl fl) 3) 0 ln fs
            | VErr k q => HrErr k q
            end)
  end.

Definition proj_tlr (X : list byte) (f : fres) : option tlrret :=
  match f with
  | FNone => None
  | FErr _ _ p _ _ _ err _ => Some (if err then TrErr (Z.to_nat p) else TrWait)
  | FDone _ p _ _ _ _ tbl _ =>
      Some (match P.(p_tlr) (efields (firstn (Z.to_nat p) X) tbl) with inl ts => TrDone (Z.to_nat p) ts | inr q => TrErr q end)
  end.

Definition mach_head (x : HapFV.HapOct.octs) (r : headret) : Prop :=
  match x with
  | [] => r = HrWait 0 0
  | _ => exists n1 n2, proj_head (WBUF g (map o2b x) n1 n2) (HW g (map o2b x) n1 n2) = Some r
  end.
Definition mach_tlr (x : HapFV.HapOct.octs) (r : tlrret) : Prop :=
  match x with
  | [] => r = TrWait
  | _ => exists n, proj_tlr (TBUF g (map o2b x) n) (TW g (map o2b x) n) = Some r
  end.
Definition mach_stages : hstages := HStages mach_head mach_tlr.

Lemma nb_map x : nb (map o2b x) = Z.of_nat (length x).
Proof. unfold nb. rewrite length_map. reflexivity. Qed.

Lemma mach_head_ne x r : x <> [] -> mach_head x r <-> exists n1 n2, proj_head (WBUF g (map o2b x) n1 n2) (HW g (map o2b x) n1 n2) = Some r.
Proof. destruct x; [congruence|]. reflexivity. Qed.
Lemma mach_tlr_ne x r : x <> [] -> mach_tlr x r <-> exists n, proj_tlr (TBUF g (map o2b x) n) (TW g (map o2b x) n) = Some r.
Proof. destruct x; [congruence|]. reflexivity. Qed.

Lemma hflag_iand f k : (0 < k)%N -> (k < 4)%N -> hflag k (n_fl f) = iand f (Z.of_N k).
Proof.
  intros K1 K2. unfold hflag, n_fl, iand. f_equal. pose proof (Int.unsigned_range f) as R.
  assert (Hk : Int.unsigned (Int.repr (Z.of_N k)) = Z.of_N k) by (apply Int.unsigned_repr; change Int.max_unsigned with 4294967295; lia).
  assert (E : Z.of_N (N.land (Z.to_N (Int.unsigned f)) k) = Z.land (Int.unsigned f) (Z.of_N k)) by (rewrite N2Z.inj_land, Z2N.id by lia; reflexivity).
  unfold Int.and. rewrite Hk, <- E. set (n := N.land _ k) in *.
  assert (Hn : (n <= k)%N) by (unfold n; rewrite N.land_comm; destruct k as [|[[p|p|]|[p|p|]|]], (Z.to_N (Int.unsigned f)) as [|[q|q|]]; cbn; lia || (try (destruct q; cbn; lia))).
  unfold Int.eq. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). change (Int.unsigned Int.zero) with 0.
  destruct (N.eqb_spec n 0) as [-> |N]; [reflexivity|]. rewrite zeq_false; [reflexivity|lia].
Qed.

Hypothesis OK : mcfg_ok g.

(** What the stage takes from a finished run. *)
Lemma head_done x n1 n2 n st fl len l fs :
  0 < nb x -> proj_head (WBUF g x n1 n2) (HW g x n1 n2) = Some (HrDone n st fl len l fs) ->
  exists zst p f cl bl k tbl sl0, HW g x n1 n2 = FDone zst p f cl bl k tbl sl0 /\ n = Z.to_nat p /\ 0 < p <= nb x /\ head_next st fl len.
Proof.
  intros Hx E. pose proof (HW_good g OK x n1 n2 Hx) as G.
  destruct (HW g x n1 n2) as [rv zst p f cl bl err sl0|zst p f cl bl k tbl sl0|]; cbn [proj_head] in E; [destruct err; discriminate| |discriminate].
  cbn [fgood] in G. destruct G as (Gp & _ & Gs). injection E as E. do 8 eexists. split; [reflexivity|].
  destruct (p_head P _ _ _ _); [| |discriminate]; injection E as <- <- <- <- _ _; (split; [reflexivity|]); (split; [exact Gp|]).
  - unfold next_st. rewrite !(hflag_iand f F_CLEN) by reflexivity.
    destruct Gs as [(-> & G2 & _ & ->)|(-> & G2 & G1)].
    + cbn [Z.eqb Pos.eqb]. cbn [head_next]. rewrite hflag_iand by reflexivity. auto.
    + change (27 =? 26) with false. cbn iota. destruct (iand f (Z.of_N F_CLEN)) eqn:E1; cbn [head_next]; rewrite ?hflag_iand by reflexivity; auto.
      split; [exact G2|]. rewrite (G1 E1). reflexivity.
  - cbn [head_next]. split; [|reflexivity]. unfold hflag. apply negb_false_iff, N.eqb_eq. apply N.bits_inj. intros i.
    rewrite N.land_spec, N.ldiff_spec, N.bits_0. destruct i as [|[p0|p0|]]; cbn [N.testbit Pos.testbit]; rewrite ?andb_false_r; try reflexivity.
Qed.

Lemma tlr_done x n0 n ts : 0 < nb x -> proj_tlr (TBUF g x n0) (TW g x n0) = Some (TrDone n ts) ->
  exists zst p f cl bl k tbl sl0, TW g x n0 = FDone zst p f cl bl k tbl sl0 /\ n = Z.to_nat p /\ 0 < p <= nb x.
Proof.
  intros Hx E. pose proof (TW_good g OK x n0 Hx) as G.
  destruct (TW g x n0) as [rv zst p f cl bl err sl0|zst p f cl bl k tbl sl0|]; cbn [proj_tlr] in E; [destruct err; discriminate| |discriminate].
  destruct G as (Gp & _). injection E as E. do 8 eexists. split; [reflexivity|]. destruct (p_tlr P _); [|discriminate]. injection E as <- _. auto.
Qed.

Lemma firstn_pre {A} (X b : list A) n : length X = n -> firstn n (X ++ b) = X.
Proof. intros <-. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r. Qed.

Lemma proj_head_none X f r : proj_head X f = Some r -> f <> FNone.
Proof. destruct f; discriminate. Qed.
Lemma proj_tlr_none X f r : proj_tlr X f = Some r -> f <> FNone.
Proof. destruct f; discriminate. Qed.

(** IV108: [StagesOk], for any checks after the parser. *)
Theorem mach_ok : StagesOk mach_stages.
Proof.
  assert (Ne : forall x : HapFV.HapOct.octs, x <> [] -> 0 < nb (map o2b x)) by (intros [|a x] H; [congruence|rewrite nb_map; cbn [length]; lia]).
  constructor; cbn [st_head st_tlr mach_stages].
  - intros x n st fl len l fs H. destruct x as [|a x]; [discriminate H|]. apply mach_head_ne in H; [|discriminate]. destruct H as (n1 & n2 & H).
    destruct (head_done _ _ _ _ _ _ _ _ _ (Ne (a :: x) (fun Q => nil_cons (eq_sym Q))) H) as (? & p & ? & ? & ? & ? & ? & ? & _ & -> & Hp & _). rewrite nb_map in Hp. lia.
  - intros x n st fl len l fs H. destruct x as [|a x]; [discriminate H|]. apply mach_head_ne in H; [|discriminate]. destruct H as (n1 & n2 & H).
    destruct (head_done _ _ _ _ _ _ _ _ _ (Ne (a :: x) (fun Q => nil_cons (eq_sym Q))) H) as (? & p & ? & ? & ? & ? & ? & ? & _ & _ & _ & Hn). exact Hn.
  - intros c x y st fl len l fs r H K.
    destruct (c ++ x) as [|a0 x0] eqn:Ex; [discriminate H|]. rewrite <- Ex in H. assert (Nx : c ++ x <> []) by congruence. clear Ex a0 x0.
    apply (mach_head_ne _ _ Nx) in H. destruct H as (n1 & n2 & H). pose proof (Ne _ Nx) as Px.
    destruct (head_done _ _ _ _ _ _ _ _ _ Px H) as (zst & p & f & cl & bl & k & tbl & sl0 & E & En & Hp & _).
    assert (Hc : p = nb (map o2b c)) by (rewrite nb_map; lia). assert (Pc : 0 < nb (map o2b c)) by lia.
    assert (Nc : c ++ y <> []) by (destruct c; [cbn in Pc; unfold nb in Pc; cbn in Pc; lia|discriminate]).
    rewrite map_app in E, H. rewrite E in H. rewrite Hc in E. destruct (HW_own g OK _ _ _ _ _ _ _ _ _ _ _ Pc E) as (Xc & Lx & Q).
    destruct (Q (map o2b x)) as (_ & Bx). destruct (Q (map o2b y)) as (Ey & By).
    apply (mach_head_ne _ _ Nc) in K. destruct K as (m1 & m2 & K). rewrite map_app in K.
    destruct (HW_det g (map o2b c ++ map o2b y) n1 n2 m1 m2 ltac:(rewrite Ey; discriminate) (proj_head_none _ _ _ K)) as (D1 & D2).
    rewrite <- D1, <- D2, Ey, By in K. rewrite Bx, Hc in H. cbn [proj_head] in H, K.
    assert (Lc : length Xc = Z.to_nat (nb (map o2b c))) by (rewrite Lx; unfold nb; lia).
    rewrite firstn_pre in H, K by exact Lc. congruence.
  - intros x n ts H. destruct x as [|a x]; [discriminate H|]. apply mach_tlr_ne in H; [|discriminate]. destruct H as (n0 & H).
    destruct (tlr_done _ _ _ _ (Ne (a :: x) (fun Q => nil_cons (eq_sym Q))) H) as (? & p & ? & ? & ? & ? & ? & ? & _ & -> & Hp). rewrite nb_map in Hp. lia.
  - intros c x y ts r H K.
    destruct (c ++ x) as [|a0 x0] eqn:Ex; [discriminate H|]. rewrite <- Ex in H. assert (Nx : c ++ x <> []) by congruence. clear Ex a0 x0.
    apply (mach_tlr_ne _ _ Nx) in H. destruct H as (n0 & H). pose proof (Ne _ Nx) as Px.
    destruct (tlr_done _ _ _ _ Px H) as (zst & p & f & cl & bl & k & tbl & sl0 & E & En & Hp).
    assert (Hc : p = nb (map o2b c)) by (rewrite nb_map; lia). assert (Pc : 0 < nb (map o2b c)) by lia.
    assert (Nc : c ++ y <> []) by (destruct c; [unfold nb in Pc; cbn in Pc; lia|discriminate]).
    rewrite map_app in E, H. rewrite E in H. rewrite Hc in E. destruct (TW_own g OK _ _ _ _ _ _ _ _ _ _ Pc E) as (Xc & Lx & Q).
    destruct (Q (map o2b x)) as (_ & Bx). destruct (Q (map o2b y)) as (Ey & By).
    apply (mach_tlr_ne _ _ Nc) in K. destruct K as (m0 & K). rewrite map_app in K.
    destruct (TW_det g (map o2b c ++ map o2b y) n0 m0 ltac:(rewrite Ey; discriminate) (proj_tlr_none _ _ _ K)) as (D1 & D2).
    rewrite <- D1, <- D2, Ey, By in K. rewrite Bx, Hc in H. cbn [proj_tlr] in H, K.
    assert (Lc : length Xc = Z.to_nat (nb (map o2b c))) by (rewrite Lx; unfold nb; lia).
    rewrite firstn_pre in H, K by exact Lc. congruence.
Qed.

(** One result on every buffer: at most one, and at least one. *)
Theorem mach_fun : StageFun mach_stages.
Proof.
  split; cbn [st_head st_tlr mach_stages]; intros [|a x] r r'; cbn [mach_head mach_tlr]; try congruence.
  - intros (n1 & n2 & H) (m1 & m2 & K). destruct (HW_det g _ n1 n2 m1 m2 (proj_head_none _ _ _ H) (proj_head_none _ _ _ K)) as (D1 & D2). rewrite D1, D2 in H. congruence.
  - intros (n & H) (m & K). destruct (TW_det g _ n m (proj_tlr_none _ _ _ H) (proj_tlr_none _ _ _ K)) as (D1 & D2). rewrite D1, D2 in H. congruence.
Qed.

Theorem mach_total : StageTotal mach_stages.
Proof.
  assert (Ne : forall a (x : HapFV.HapOct.octs), 0 < nb (map o2b (a :: x))) by (intros; rewrite nb_map; cbn [length]; lia).
  split; cbn [st_head st_tlr mach_stages]; intros [|a x]; try (eexists; reflexivity).
  - destruct (HW_total g OK _ (Ne a x)) as (n1 & n2 & H). cbn [mach_head].
    destruct (proj_head (WBUF g (map o2b (a :: x)) n1 n2) (HW g (map o2b (a :: x)) n1 n2)) as [r|] eqn:E; [exists r, n1, n2; exact E|].
    destruct (HW g _ n1 n2); try discriminate E. congruence.
  - destruct (TW_total g OK _ (Ne a x)) as (n & H). cbn [mach_tlr].
    destruct (proj_tlr (TBUF g (map o2b (a :: x)) n) (TW g (map o2b (a :: x)) n)) as [r|] eqn:E; [exists r, n; exact E|].
    destruct (TW g _ n); try discriminate E. congruence.
Qed.

End STAGES.

(** ** IV109: the C code *)

(** The premises of [H1Main.body_ok], for the buffer [ox] and the state in
    which [h1m_init_req] and h1_parse_msg_hdrs leave [h1m]. *)
Section BODY.
Variables (g : mcfg) (P : mpost).
Hypothesis OK : mcfg_ok g.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (ox : HapFV.HapOct.octs) (pbuf : permission).
Variables (slp : option (block * Z)) (csl : list cell) (Rc : list massert).
Variables (bm : block) (om : Z) (h_next h_ec h_es : int) .
Variables (hb : block) (ho : Z) (ht0 : list memval).
Variables (c : lx) (yc : ly).
Hypothesis Hlx : lxok c.
Hypothesis Hly : lyok yc.
Local Notation x := (map o2b ox).
Local Notation hnum := (m_hnum g).
Hypothesis Hht0 : Z.of_nat (length ht0) = 32 * Int.unsigned hnum.
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hbuf : 0 <= so /\ so + nb x < Ptrofs.modulus.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
Hypothesis Hfp_hdng : forall o, 0 <= o < 12 -> fpw b_hdng o.
Hypothesis Hfp_buf : forall o, so <= o < so + nb x -> fpw bb o.
Hypothesis Hfp_hdr : forall o, ho <= o < ho + 32 * Int.unsigned hnum -> fpw hb o.
Hypothesis Hhb : Mem.valid_block m0 hb.
Hypothesis Hho : (8 | ho).
Hypothesis Hhob : 0 <= ho /\ ho + 32 * Int.unsigned hnum < Ptrofs.modulus.
Hypothesis Hhn : Int.unsigned hnum <= Int.max_signed.
Hypothesis Hxlen : nb x <= Int.max_signed.
Hypothesis Hx0 : ox <> [].
Hypothesis Hpbuf : perm_order pbuf Writable.
Hypothesis Hte : te_ok (m_cc g).
Hypothesis Hcl : cl_ok (m_cc g).
Hypothesis Hconn : conn_ok (m_cc g).
Hypothesis Hupg : upg_ok (m_cc g).
Hypothesis Hauth : auth_ok (m_cc g).
(** The exits. *)
Hypothesis Hslp : match slp with
                  | None => True
                  | Some (b, o) => 0 <= o /\ o + 56 < Ptrofs.modulus /\ (8 | o) /\ (forall o', o <= o' < o + 56 -> fpw b o') /\
                                   length (cmv csl) = 56%nat
                  end.
Hypothesis Hfr : forall id ty, In (id, ty) (fn_vars fmain) -> ~ Mem.valid_block m0 (bf id).
Hypothesis Hnd : NoDup (map blk3 (blocks_of_env ge (env_of bf))).
Hypothesis Hlu : forall id n, In (id, n) LOCSU -> lin bf Rc id n.
Hypothesis Hbm : Mem.valid_block m0 bm.
Hypothesis Hbs : match slp with None => True | Some (b, _) => Mem.valid_block m0 b end.

(** From [http_msg_rqbefore] the C code returns through an exit that
    [FPOST ... f] describes: the return value and [h1m] as written are
    those of [f].  [r] is the projection of [f]; [FPOST] says nothing of
    [P], of [X], or of [r] where it differs from [f].  No bound on the number of transitions is left,
    so this includes that the code reaches the exit. *)
Theorem body_head k le m :
  call_cont k = kc ->
  RqBase.REL bf m0 fpw (RQO bf hb ho ht0 c yc (slpR slp csl ++ Rc)) bb so x pbuf (Vptr hb (Ptrofs.repr ho)) (vslp_of slp) hnum bm om
    Int.zero h_next h_ec h_es Int64.zero Int64.zero RULES (rq0 (m_fl g) (m_fo g) (m_fx g)) le m ->
  exists f X r, (exists n1 n2, f = HW g x n1 n2 /\ X = WBUF g x n1 n2) /\ proj_head P X f = Some r /\ mach_head g P ox r /\ length X = length ox /\
    reaches (State fmain (Sgoto (lbl_id RqBefore)) k (env_of bf) le m)
      (FPOST kc bf m0 fpw bb so pbuf slp Rc bm om h_ec h_es hb ho X f).
Proof.
  intros Hk HR.
  assert (Hx : 0 < nb x) by (rewrite nb_map; destruct ox; [congruence|cbn [length]; lia]).
  destruct (HW_total g OK x Hx) as (n1 & n2 & N). destruct (inv0 g x Hx) as [I1 I2].
  destruct (proj_head P (WBUF g x n1 n2) (HW g x n1 n2)) as [r|] eqn:E; [|destruct (HW g x n1 n2); [discriminate E|discriminate E|congruence]].
  exists (HW g x n1 n2), (WBUF g x n1 n2), r. split; [exists n1, n2; auto|]. split; [exact E|]. split; [apply mach_head_ne; [exact Hx0|]; exists n1, n2; exact E|].
  split; [rewrite (WBUF_len g OK x n1 n2 Hx), length_map; reflexivity|].
  eapply (body_ok kc bf m0 fpw bb so x pbuf slp csl Rc hnum bm om Int.zero h_next h_ec h_es Int64.zero Int64.zero RULES hb ho ht0 (m_cc g) c yc);
    first [eassumption | exact (mo_wf g OK) | reflexivity | (destruct ox; [congruence|cbn; lia])].
Qed.
End BODY.
