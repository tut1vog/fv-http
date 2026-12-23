(** * IV128: the counters of [http_hdng_chk] do not change a parse

    [http_harden] records in two static words which rules it met ([found])
    and which it applied ([fixed]).  They are shared by all requests, so
    between two calls anything may have been added to them, and the machine
    starts from arbitrary ones ([m_fo], [m_fx]).  This file proves that
    what a call gives does not depend on them ([HW_cnt]; for resumed calls, [MachCatch.mcall_cnt]).

    It is not immediate: [http_msg_complete_header] reads one bit of
    [found] ([HTTP_HRD_REJ_USCORE_HDR_NAM]) to decide whether to look for
    an underscore in the name.  The bit is a shortcut: it is set whenever
    the name just read has one ([us]), and without an underscore the block
    does nothing.

    Of the parsers of Content-Length and Upgrade, which also count, this is
    a premise ([ccs_cnt]), read from c/hap_h1.c like [ccs_bits]. *)
From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Lib Ist Callee Mach RqBase RqRun MachH MachC HdBase HdCBase HdC UriM MachL HdRunM HdRun H1Run H1Main MachExt MachRun MachSim MachStage.
Import ListNotations.
Local Open Scope Z_scope.

Definition ccs_cnt (cc : ccs) : Prop :=
  (forall v bl nf r fo fx fo' fx', fst (fst (cl_c cc v bl nf r fo fx)) = fst (fst (cl_c cc v bl nf r fo' fx'))) /\
  (forall v f r fo fx fo' fx', fst (fst (upg_c cc v f r fo fx)) = fst (fst (upg_c cc v f r fo' fx'))).

Lemma harden_ret rules fo fx k : exists fo' fx', harden rules fo fx k = (fo', fx', if Int.eq (Int.and rules k) Int.zero then Int.zero else Int.one).
Proof.
  unfold harden. destruct (Int.eq (Int.and (Int.or rules (Int.not fo)) k) Int.zero) eqn:E.
  - do 2 eexists. replace (Int.eq (Int.and rules k) Int.zero) with true; [reflexivity|]. symmetry.
    pose proof (Int.eq_spec (Int.and (Int.or rules (Int.not fo)) k) Int.zero) as Q. rewrite E in Q.
    replace (Int.and rules k) with Int.zero; [apply Int.eq_true|].
    rewrite Int.and_or_distrib_l in Q. apply Int.same_bits_eq. intros i Hi. apply (f_equal (fun z => Int.testbit z i)) in Q.
    rewrite Int.bits_or, !Int.bits_and, Int.bits_zero in * by exact Hi. destruct (Int.testbit rules i && Int.testbit k i); [discriminate Q|reflexivity].
  - destruct (Int.eq (Int.and rules k) Int.zero); do 2 eexists; reflexivity.
Qed.

(** Bit 4 of [found] stays, and is set by [http_harden(4)]. *)
Lemma iand4 f : iand f 4 = Int.testbit f 2.
Proof.
  unfold iand. destruct (Int.testbit f 2) eqn:E.
  - apply negb_true_iff, Int.eq_false. intros Q. apply (f_equal (fun z => Int.testbit z 2)) in Q.
    rewrite Int.bits_and, E, Int.bits_zero in Q by (vm_compute; split; congruence). discriminate Q.
  - apply negb_false_iff. replace (Int.and f (Int.repr 4)) with Int.zero; [apply Int.eq_true|]. apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_zero, Int.bits_and by exact Hi. destruct (Z.eq_dec i 2) as [->|N]; [rewrite E; reflexivity|].
    replace (Int.testbit (Int.repr 4) i) with false; [symmetry; apply andb_false_r|]. symmetry.
    change 4 with (two_p 2). rewrite Int.testbit_repr by exact Hi. change (two_p 2) with (2 ^ 2). rewrite Z.pow2_bits_false by lia. reflexivity.
Qed.
Lemma harden_4 rules fo fx k : iand fo 4 = true -> iand (fst (fst (harden rules fo fx k))) 4 = true.
Proof.
  rewrite !iand4. intros H. unfold harden. repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn [fst]; try exact H;
    rewrite Int.bits_or, H by (vm_compute; split; congruence); reflexivity.
Qed.
Lemma harden_4s rules fo fx : iand (fst (fst (harden rules fo fx (Int.repr 4)))) 4 = true.
Proof.
  destruct (iand fo 4) eqn:F; [apply harden_4; exact F|]. rewrite iand4 in *. unfold harden.
  destruct (Int.eq (Int.and (Int.or rules (Int.not fo)) (Int.repr 4)) Int.zero) eqn:E.
  - exfalso. pose proof (Int.eq_spec (Int.and (Int.or rules (Int.not fo)) (Int.repr 4)) Int.zero) as Q. rewrite E in Q.
    apply (f_equal (fun z => Int.testbit z 2)) in Q.
    rewrite Int.bits_and, Int.bits_or, Int.bits_not, F, Int.bits_zero in Q by (vm_compute; split; congruence).
    change (Int.testbit (Int.repr 4) 2) with true in Q. rewrite orb_true_r in Q. discriminate Q.
  - destruct (Int.eq (Int.and rules (Int.repr 4)) Int.zero); cbn [fst]; rewrite Int.bits_or by (vm_compute; split; congruence); apply orb_true_r.
Qed.

(** ** The request line *)
Section RQ.
Variables (hnum rules : int) (x : list byte).

Ltac two_harden :=
  repeat match goal with |- context [harden rules ?a ?b ?k] =>
    lazymatch goal with E : harden rules a b k = _ |- _ => fail | _ => idtac end;
    let fo := fresh "fo" in let fx := fresh "fx" in let E := fresh "Eh" in
    destruct (harden_ret rules a b k) as (fo & fx & E); rewrite E end.

Lemma rstep_cnt L s fo fx : exists fo' fx',
  rstep x hnum rules L (set_hd s fo fx) = (fst (rstep x hnum rules L s), set_hd (snd (rstep x hnum rules L s)) fo' fx').
Proof.
  destruct L; cbv [rstep rqline_eol rquri2 eat]; cbv zeta; cbn [pi sk sol hc st sl flags found fixed set_hd set_sl set_st set_flags set_sol set_pi];
    two_harden; cases_if; cbn [fst snd]; do 2 eexists; reflexivity.
Qed.

Lemma mrun_cnt n : forall L s fo fx, exists fo' fx',
  mrun x hnum rules n L (set_hd s fo fx) = (fst (mrun x hnum rules n L s), set_hd (snd (mrun x hnum rules n L s)) fo' fx').
Proof.
  induction n as [|n IH]; intros L s fo fx; cbn [mrun]; [do 2 eexists; reflexivity|].
  destruct (term L); [do 2 eexists; reflexivity|].
  destruct (rstep_cnt L s fo fx) as (fo1 & fx1 & E). rewrite E. destruct (rstep x hnum rules L s) as [L' s']. cbn [fst snd]. apply IH.
Qed.
End RQ.

(** ** The header section *)
Section HD.
Variables (hnum h1st rules : int) (sk : Z) (cc : ccs).
Hypothesis Hwf : ccs_wf cc.
Hypothesis Hlen : ccs_len cc.
Hypothesis Hcnt : ccs_cnt cc.
Hypothesis H29 : Int.eq h1st (Int.repr 29) = false.
Local Notation HI := (HINV sk hnum).
Local Notation run := (hrun hnum h1st rules sk cc).
Local Notation hcmp := (hcomplete cc sk rules h1st hnum).

(** An underscore in the name being read has been recorded. *)
Definition usb (X : list byte) (s : hs) (e : Z) : Prop := forall j, sk + hsol s <= j < e -> sgn X j = 95 -> iand (hfound s) 4 = true.
Definition us (L : hlbl) (X : list byte) (s : hs) : Prop :=
  match L with
  | HdrName => usb X s (hpi s)
  | HdrL1Sp | HdrL1Lf | HdrL1Lws | HdrVal | HdrVal2 | HdrL2Lf | HdrL2Lws | Complete => usb X s (sk + hcol s)
  | _ => True
  end.

Lemma us_step L X s : hlab L = true -> HI L X s -> us L X s -> us (fst (hstep X sk rules h1st L s)) X (snd (hstep X sk rules h1st L s)).
Proof.
  intros HL HI0 H.
  assert (G4 : forall fo fx k, iand fo 4 = true -> iand (fst (fst (harden rules fo fx k))) 4 = true) by (intros; apply harden_4; assumption).
  pose proof (harden_4s rules) as G4s.
  destruct L; try discriminate HL; cbv [hstep hval2 heat hharden]; cbv zeta; rewrite ?H29;
    repeat match goal with |- context [harden rules ?a ?b ?k] =>
      pose proof (G4 a b k); try pose proof (G4s a b); destruct (harden rules a b k) as [[? ?] ?]; cbn [fst snd] in * end;
    cases_if; cbn [fst snd us]; try exact I; unfold usb in *; cbn [us hpi hsol hcol hfound hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd] in *;
    intros j Hj Hs; try lia; try (apply H with (j := j); [lia|exact Hs]); auto.
  all: destruct (Z.eq_dec j (hpi s)) as [->|N]; [|try (apply H with (j := j); [lia|exact Hs]); try (match goal with K : _ -> iand _ 4 = true |- _ => apply K end; apply H with (j := j); [lia|exact Hs])].
  all: try match goal with K : (_ =? 95) = false |- _ => apply Z.eqb_neq in K; congruence end; auto.
  all: match goal with K : _ -> iand _ 4 = true |- _ => apply K end; eapply H; [exact Hj|exact Hs].
Qed.

Lemma hstep_cnt L X s fo fx : exists fo' fx',
  hstep X sk rules h1st L (hset_hd s fo fx) = (fst (hstep X sk rules h1st L s), hset_hd (snd (hstep X sk rules h1st L s)) fo' fx').
Proof.
  destruct L; cbv [hstep hval2 heat hharden]; cbv zeta;
    cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd];
    repeat match goal with |- context [harden rules ?a ?b ?k] =>
      let fo := fresh "fo" in let fx := fresh "fx" in let E := fresh "Eh" in destruct (harden_ret rules a b k) as (fo & fx & E); rewrite E; clear E end;
    rewrite ?H29; cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd];
    cases_if; cbn [fst snd]; do 2 eexists; reflexivity.
Qed.

Lemma htail_cnt X s fo fx : htail sk X (hset_hd s fo fx) = (fst (htail sk X s), hset_hd (snd (htail sk X s)) fo fx).
Proof. unfold htail. cbv zeta. cbn [hpi hset_sol hset_hd]. cases_if; reflexivity. Qed.

Definition dhd (r : dres) (fo fx : int) : dres :=
  match r with DSkip s x => DSkip (hset_hd s fo fx) x | DAdd s x v => DAdd (hset_hd s fo fx) x v | DOut L s x => DOut L (hset_hd s fo fx) x end.

Local Ltac fin := cbn [fst snd]; repeat match goal with |- context [if ?b then _ else _] => destruct b end; do 2 eexists; reflexivity.

Lemma hchain_cnt X s np nl vp vl fo fx : exists fo' fx',
  hchain cc rules h1st X (hset_hd s fo fx) np nl vp vl = dhd (hchain cc rules h1st X s np nl vp vl) fo' fx'.
Proof.
  destruct Hcnt as (Ccl & Cup). unfold hchain. cbv zeta. cbn [hflags hbl hfound hfixed hidx hl hhc hset_hd].
  destruct (negb _ && _); [do 2 eexists; reflexivity|]. destruct (_ && _); [do 2 eexists; reflexivity|].
  destruct (ieqb _ s_te). { destruct (te_c cc _ _). fin. }
  destruct (ieqb _ s_cl).
  { pose proof (Ccl (MachC.sub X vp vl) (hbl s) (if iand (hflags s) 1 then 1 else 0) rules fo fx (hfound s) (hfixed s)) as Q.
    destruct (cl_c cc _ _ _ _ fo fx) as [[[[[r bl] off] len] fo1] fx1], (cl_c cc _ _ _ _ (hfound s) _) as [[[[[r' bl'] off'] len'] fo2] fx2].
    cbn [fst] in Q. injection Q as -> -> -> ->. fin. }
  destruct (ieqb _ s_conn). { destruct (conn_c cc _ _) as [[fl len] ys]. fin. }
  destruct (ieqb _ s_upg).
  { pose proof (Cup (MachC.sub X vp vl) (hflags s) rules fo fx (hfound s) (hfixed s)) as Q.
    destruct (upg_c cc _ _ _ fo fx) as [[[[fl len] ys] fo1] fx1], (upg_c cc _ _ _ (hfound s) _) as [[[[fl' len'] ys'] fo2] fx2].
    cbn [fst] in Q. injection Q as -> -> ->. fin. }
  destruct (negb _ && _); [|do 2 eexists; reflexivity].
  destruct (hidx s =? -1); [destruct (auth_c cc _); do 2 eexists; reflexivity|].
  destruct (nth _ _ _) as [[[np' nl'] hp] hln]. destruct (negb _); [do 2 eexists; reflexivity|].
  unfold hharden. cbn [hfound hfixed hset_hd]. destruct (harden_ret rules fo fx (Int.repr 1)) as (? & ? & ->), (harden_ret rules (hfound s) (hfixed s) (Int.repr 1)) as (? & ? & ->).
  fin.
Qed.

Lemma has_us_sub X a l : 0 <= a -> has_us_b (MachC.sub X a l) = true -> exists j, a <= j < a + l /\ sgn X j = 95.
Proof.
  intros Ha H. unfold has_us_b in H. apply existsb_exists in H. destruct H as (b & Hi & Hb). apply Z.eqb_eq in Hb.
  apply In_nth with (d := Byte.zero) in Hi. destruct Hi as (i & Hi & <-). unfold MachC.sub in *. rewrite length_firstn, length_skipn in Hi.
  exists (a + Z.of_nat i). split; [lia|]. unfold sgn, bat. replace (Z.to_nat (a + Z.of_nat i)) with (Z.to_nat a + i)%nat by lia.
  rewrite <- nth_skipn. rewrite nth_firstn in Hb. destruct (Nat.ltb_spec i (Z.to_nat l)); [exact Hb|lia].
Qed.

Lemma hbody_cnt X s np nl vp vl fo fx : 0 <= np ->
  (forall j, np <= j < np + nl -> sgn X j = 95 -> iand (hfound s) 4 = true) -> (forall j, np <= j < np + nl -> sgn X j = 95 -> iand fo 4 = true) ->
  exists fo' fx', hbody cc rules h1st X (hset_hd s fo fx) np nl vp vl = dhd (hbody cc rules h1st X s np nl vp vl) fo' fx'.
Proof.
  intros Hn U1 U2. unfold hbody. cbv zeta. rewrite H29. cbn [negb hfound hset_hd].
  destruct (has_us_b (MachC.sub X np nl)) eqn:Eu.
  - destruct (has_us_sub _ _ _ Hn Eu) as (j & J1 & J2). rewrite (U1 j J1 J2), (U2 j J1 J2).
    unfold hharden. cbn [hfound hfixed hset_hd].
    destruct (harden_ret rules fo fx (Int.repr 16)) as (fo1 & fx1 & ->), (harden_ret rules (hfound s) (hfixed s) (Int.repr 16)) as (fo2 & fx2 & ->).
    destruct (negb _); [do 2 eexists; reflexivity|].
    destruct (hchain_cnt X (hset_hd s fo2 fx2) np nl vp vl fo1 fx1) as (fo3 & fx3 & E). exists fo3, fx3. exact E.
  - destruct (iand fo 4), (iand (hfound s) 4); apply hchain_cnt.
Qed.

Lemma hcomplete_cnt X s fo fx : HI Complete X s -> us Complete X s -> us Complete X (hset_hd s fo fx) ->
  exists fo' fx', hcmp X (hset_hd s fo fx) = (fst (fst (hcmp X s)), hset_hd (snd (fst (hcmp X s))) fo' fx', snd (hcmp X s)).
Proof.
  intros (HC & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5) U1 U2. destruct HC as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4).
  unfold us, usb in U1, U2. cbn [hsol hcol hfound hset_hd] in U2.
  unfold hcomplete. cbv zeta. cbn [heol hsov hhc hsol hcol hset_hd hset_sov hset_eol].
  set (sov := trim1 _ _ _ _ _). set (eol := trim2 _ _ _ _ _). destruct (Int.unsigned hnum <=? hhc s); [do 2 eexists; reflexivity|].
  set (s0 := hset_sov (hset_eol s eol) sov).
  destruct (hbody_cnt X s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov) fo fx) as (fo1 & fx1 & E);
    [lia|intros j Hj; apply U1; lia|intros j Hj; apply U2; lia|].
  change (hset_sov (hset_eol (hset_hd s fo fx) eol) sov) with (hset_hd s0 fo fx). rewrite E.
  destruct (hbody cc rules h1st X s0 _ _ _ _) as [s' X'|s' X' [vp vl]|L s' X']; cbn [dhd].
  - rewrite htail_cnt. destruct (htail sk X' s'). do 2 eexists. reflexivity.
  - change (hadd (hset_hd s' fo1 fx1) ?h) with (hset_hd (hadd s' h) fo1 fx1). rewrite htail_cnt. destruct (htail sk X' _). do 2 eexists. reflexivity.
  - do 2 eexists. reflexivity.
Qed.

Lemma us_cmp X s : HI Complete X s -> us (fst (fst (hcmp X s))) (snd (hcmp X s)) (snd (fst (hcmp X s))).
Proof.
  intros (HC & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5). destruct HC as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4).
  assert (T : forall Y t, us (fst (htail sk Y t)) Y (snd (htail sk Y t))).
  { intros Y t. unfold htail. cbv zeta. cases_if; cbn [fst snd us]; try exact I. unfold usb. cbn [hpi hsol hset_sol]. intros j Hj. lia. }
  unfold hcomplete. cbv zeta.
  pose proof (trim1_range sk X (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia)) as Hsov.
  set (sov := trim1 sk X _ (hsov s) (heol s)) in *.
  pose proof (trim2_range sk X (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia)) as Heol.
  set (eol := trim2 sk X _ (heol s) sov) in *.
  cbn [hhc hsol hcol hset_sov hset_eol]. destruct (_ <=? _); [exact I|]. set (s0 := hset_sov (hset_eol s eol) sov).
  pose proof (hbody_dinv rules h1st cc Hwf X s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov) ltac:(lia) ltac:(lia) ltac:(unfold nb in *; lia)) as D.
  destruct (hbody cc rules h1st X s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov)) as [s' X'|s' X' [vp vl]|L s' X']; cbn [dinv] in D.
  - pose proof (T X' s') as Q. destruct (htail sk X' s'). exact Q.
  - match goal with |- context [htail sk X' ?s3] => pose proof (T X' s3) as Q; destruct (htail sk X' s3) end. exact Q.
  - destruct D as ([-> | ->] & _); exact I.
Qed.

Lemma hinv_cnt L X s fo fx : HI L X s -> HI L X (hset_hd s fo fx).
Proof. destruct L; exact (fun H => H). Qed.

Lemma hrun_cnt n : forall L X s fo fx, HI L X s -> us L X s -> us L X (hset_hd s fo fx) -> exists fo' fx',
  run n L X (hset_hd s fo fx) = (fst (fst (run n L X s)), hset_hd (snd (fst (run n L X s))) fo' fx', snd (run n L X s)).
Proof.
  induction n as [|n IH]; intros L X s fo fx H U1 U2; [do 2 eexists; reflexivity|].
  destruct (hstop L) eqn:Es; [rewrite !hrun_stop by exact Es; do 2 eexists; reflexivity|].
  destruct (hstop_cases _ Es) as [E|E].
  - rewrite !hrun_S by exact E. destruct (hstep_cnt L X s fo fx) as (fo1 & fx1 & Q).
    pose proof (us_step L X (hset_hd s fo fx) E (hinv_cnt _ _ _ _ _ H) U2) as U2'. rewrite Q in *. cbn [fst snd] in *.
    apply IH; [exact (hinv_step sk rules h1st hnum L X s E H)|exact (us_step L X s E H U1)|exact U2'].
  - subst L. rewrite !hrun_C. destruct (hcomplete_cnt X s fo fx H U1 U2) as (fo1 & fx1 & Q).
    pose proof (us_cmp X (hset_hd s fo fx) (hinv_cnt _ _ _ _ _ H)) as U2'. rewrite Q in *. cbn [fst snd] in *.
    apply IH; [exact (hinv_cmp sk rules h1st hnum cc Hwf Hlen X s H)|exact (us_cmp X s H)|exact U2'].
Qed.

(** ** The last line *)
Lemma ltail_cnt l k s tbl fo fx : lres_f l k (ltail rules (hset_hd s fo fx) tbl) = lres_f l k (ltail rules s tbl).
Proof.
  unfold ltail, hharden. cbn [hflags hfound hfixed hset_hd].
  destruct (harden_ret rules fo fx (Int.repr 2048)) as (? & ? & ->), (harden_ret rules (hfound s) (hfixed s) (Int.repr 2048)) as (? & ? & ->).
  cases_if; reflexivity.
Qed.
Lemma ladd_cnt l k X sch aa al s ret tbl fo fx : lres_f l k (ladd rules hnum X sch aa al (hset_hd s fo fx) ret tbl) = lres_f l k (ladd rules hnum X sch aa al s ret tbl).
Proof.
  unfold ladd. cbn [hidx hhc hl hsol hset_hd]. destruct (_ && _ && _).
  - destruct (_ <=? _); [reflexivity|]. exact (ltail_cnt l k (hset_hc s (hhc s + 2)) _ fo fx).
  - exact (ltail_cnt l k (hset_hc s (hhc s + 1)) _ fo fx).
Qed.
Lemma lstep_cnt l k X s fo fx : lres_f l k (lstep cc rules hnum l X (hset_hd s fo fx)) = lres_f l k (lstep cc rules hnum l X s).
Proof.
  unfold lstep. cbv zeta. unfold host_of. cbn [hpi hhc hl hsol hflags hidx hset_hd hset_pi].
  destruct (negb _); [reflexivity|]. destruct (_ <=? _); [reflexivity|]. destruct (iand _ _); [reflexivity|].
  destruct (ul l =? 0); [reflexivity|].
  destruct (_ =? 42). { destruct (_ || _); [reflexivity|]. exact (ltail_cnt l k (hset_hc (hset_pi s (hpi s + 1)) (hhc s + 1)) _ fo fx). }
  destruct (_ =? 47). { destruct (_ =? 7); [reflexivity|]. exact (ltail_cnt l k (hset_hc (hset_pi s (hpi s + 1)) (hhc s + 1)) _ fo fx). }
  destruct (scheme_m X (up l) (ul l)) as [[sa n]|].
  - destruct (auth_m _ _ _) as [aa al]. destruct (auth_c cc _); [reflexivity|]. destruct (_ =? 7); [reflexivity|]. destruct (_ && _); [reflexivity|].
    destruct (_ <? 0); [reflexivity|]. exact (ladd_cnt l k X (Some (sa, n)) aa al (hset_pi s (hpi s + 1)) _ _ fo fx).
  - destruct (auth_m _ _ _) as [aa al]. destruct (auth_c cc _); [reflexivity|]. destruct (negb (_ =? 7)); [reflexivity|].
    destruct (vconn_m _ _ _ _ _) as [ret host']. destruct (_ <? 0); [reflexivity|].
    destruct host' as [[? hl']|]; [exact (ladd_cnt l k X None aa al (hset_hl (hset_pi s (hpi s + 1)) (set_hvl (hl s) (Z.to_nat (hidx s)) hl')) _ _ fo fx)|].
    exact (ladd_cnt l k X None aa al (hset_pi s (hpi s + 1)) _ _ fo fx).
Qed.
End HD.

(** ** The whole call *)
Definition set_cnt (g : mcfg) (fo fx : int) : mcfg := MCfg (m_hnum g) (m_cc g) (m_fl g) fo fx.
Lemma cnt_ok g fo fx : mcfg_ok g -> mcfg_ok (set_cnt g fo fx).
Proof. intros [A B C D]. constructor; assumption. Qed.

Theorem HW_cnt g fo fx x n1 n2 : mcfg_ok g -> ccs_cnt (m_cc g) -> 0 < nb x ->
  HW (set_cnt g fo fx) x n1 n2 = HW g x n1 n2 /\ WBUF (set_cnt g fo fx) x n1 n2 = WBUF g x n1 n2.
Proof.
  intros OK Hc Hx. unfold HW, WBUF, WRES, WX. cbn [set_cnt m_hnum m_cc m_fl m_fo m_fx].
  change (rq0 (m_fl g) fo fx) with (set_hd (rq0 (m_fl g) (m_fo g) (m_fx g)) fo fx).
  destruct (mrun_cnt (m_hnum g) RULES x n1 RqBefore (rq0 (m_fl g) (m_fo g) (m_fx g)) fo fx) as (fo1 & fx1 & E). rewrite E. clear E.
  destruct (inv0 g x Hx) as [I1 I2]. pose proof (mrun_inv x (m_hnum g) RULES n1 _ _ I1 I2) as J. cbv zeta in J.
  destruct (mrun x (m_hnum g) RULES n1 RqBefore (rq0 (m_fl g) (m_fo g) (m_fx g))) as [L1 s1]. cbn [fst snd] in *. destruct L1; try (split; reflexivity).
  - pose proof (hsof_inv g x s1 J) as Hh. change (hs_of Int64.zero Int64.zero (set_hd s1 fo1 fx1)) with (hset_hd (hs_of Int64.zero Int64.zero s1) fo1 fx1).
    change (sk (set_hd s1 fo1 fx1)) with (sk s1). change (sl (set_hd s1 fo1 fx1)) with (sl s1).
    destruct (hrun_cnt (m_hnum g) Int.zero RULES (sk s1) (m_cc g) (mo_wf g OK) (mo_len g OK) Hc eq_refl n2 HdrFirst' x _ fo1 fx1 Hh I I) as (fo2 & fx2 & Q).
    rewrite Q. clear Q. destruct (hrun (m_hnum g) Int.zero RULES (sk s1) (m_cc g) n2 HdrFirst' x (hs_of Int64.zero Int64.zero s1)) as [[L2 s2] X2]. cbn [fst snd]. split; [|reflexivity].
    destruct L2; try reflexivity. exact (lstep_cnt (m_hnum g) RULES (m_cc g) (sl s1) (sk s1) X2 s2 fo2 fx2).
  - split; [|reflexivity]. change (sl (set_hd s1 fo1 fx1)) with (sl s1). change (sk (set_hd s1 fo1 fx1)) with (sk s1).
    exact (lstep_cnt (m_hnum g) RULES (m_cc g) (sl s1) (sk s1) x (hs_of Int64.zero Int64.zero s1) fo1 fx1).
Qed.
