(** * IV696: a header call that waits has not looked past an empty line

    [HapInc.ic_wait]: a waiting call saves the length of the buffer as the
    parser's position.  [mach_stops]: on a run that rewrote nothing
    ([HapInc.Quiet]) this position is not past the first empty line, for
    octets that do not begin with a CR or LF.  So what a waiting parser has
    looked at is not past the header section of the message it reads,
    whatever stands behind it in the buffer, and whether or not one call
    would accept that message.

    [MachCatch.mach_wait_not_done] does not give this: it speaks of a
    section that one call accepts, and a resumed call can wait where one
    call refuses ([MachIncWit.delayed]).

    The proof: [InvS] says of a label and a position that no LF CR LF ends
    at or before it, and what the last octets are not.  The silent scan
    keeps it ([invs_step]), so does the whole machine ([rq_invs],
    [hd_invs]), and so do the calls of a quiet run ([quiet_good]).  Like
    [mach_catchup] this is about the relation [mcall]; that the C function
    makes these calls is H8k5.  No axiom. *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Lib Ist Glob Callee Mach RqBase RqRun MachH MachC HdBase HdCBase HdC UriM MachL HdRunM HdRun H1Run H1Main MachExt MachRun MachSim MachStage MachCnt MachInc MachCatch.
From HapFV Require HapOct HapState HapInc.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The two octets of a line end, by the parser's classes *)
Definition eolb (s : Z) : bool := (s =? 10) || (s =? 13).
Definition clsb (b : byte) (k : Z) : bool := negb (Int.eq (Int.and (Int.repr (ccv b)) (Int.repr k)) Int.zero).
Definition eol_tab (b : byte) : bool :=
  let s := Byte.signed b in
  Bool.eqb (clsb b 16) (eolb s) && implb (eolb s) (negb (clsb b 32) && negb (clsb b 8) && negb (clsb b 64) && (Byte.unsigned b <? 32) && negb ((s - 33) mod 256 <=? 93)).
Lemma eol_all b : eol_tab b = true.
Proof.
  assert (T : forallb (fun n => eol_tab (Byte.repr (Z.of_nat n))) (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in T. pose proof (Byte.unsigned_range b) as R. change Byte.modulus with 256 in R.
  specialize (T (Z.to_nat (Byte.unsigned b)) ltac:(apply in_seq; lia)). cbv beta in T. rewrite Z2Nat.id, Byte.repr_unsigned in T by lia. exact T.
Qed.
Lemma eol_cls x i : cls x i 16 = eolb (sgn x i) /\ (eolb (sgn x i) = true -> cls x i 32 = false /\ cls x i 8 = false /\ cls x i 64 = false /\ (Byte.unsigned (bat x i) <? 32) = true /\ ((sgn x i - 33) mod 256 <=? 93) = false).
Proof.
  pose proof (eol_all (bat x i)) as T. unfold eol_tab in T. cbv zeta in T. fold (sgn x i) in T. change (clsb (bat x i)) with (cls x i) in T. apply andb_true_iff in T as (T1 & T2).
  apply eqb_prop in T1. split; [exact T1|]. intros E. rewrite E in T2. cbn [implb] in T2. rewrite !andb_true_iff, !negb_true_iff in T2. tauto.
Qed.
Lemma eolb_no s : eolb s = false <-> s <> 10 /\ s <> 13.
Proof. unfold eolb. rewrite orb_false_iff, !Z.eqb_neq. tauto. Qed.

(** ** What a label says of the octets before its position *)
Definition LCL (x : list byte) (j : Z) : Prop := sgn x j = 10 /\ sgn x (j + 1) = 13 /\ sgn x (j + 2) = 10.
Definition NL (x : list byte) (p : Z) : Prop := forall j, 0 <= j -> j + 3 <= p -> ~ LCL x j.
Definition NC (x : list byte) (p : Z) : Prop := 2 <= p -> sgn x (p - 2) = 10 -> sgn x (p - 1) = 13 -> False.
Definition NF (x : list byte) (p : Z) : Prop := 1 <= p -> eolb (sgn x (p - 1)) = false.
Definition lab_inv (x : list byte) (M : slab) (p : Z) : Prop :=
  match M with
  | SQ RqBefore => p = 0
  | SQ RqBeforeCr => False
  | SQ RqLineEnd | SH HdrL1Lf | SH HdrL2Lf => NC x p
  | SH HdrFirst' | SH HdrL1Lws | SH HdrL2Lws | SH Complete | SH HdrName | SH LastLf' => True
  | _ => NF x p
  end.
Definition InvS (x : list byte) (M : slab) (p : Z) : Prop := 0 <= p /\ NL x p /\ lab_inv x M p.
Definition Starts (x : list byte) : Prop := eolb (sgn x 0) = false.

Lemma nl_step x p : NL x p -> sgn x p <> 10 \/ NC x p -> NL x (p + 1).
Proof.
  intros H D j J0 J1 (A & B & Cj). destruct (Z.eq_dec (j + 2) p) as [E|E]; [|exact (H j J0 ltac:(lia) (conj A (conj B Cj)))].
  destruct D as [D|D]; [congruence|]. apply D; [lia| |]; [replace (p - 2) with j by lia|replace (p - 1) with (j + 1) by lia]; assumption.
Qed.
Lemma nf_nc x p : NF x p -> NC x p.
Proof. intros H L _ E. specialize (H ltac:(lia)). rewrite E in H. discriminate H. Qed.
Lemma nf_next x p : eolb (sgn x p) = false -> NF x (p + 1).
Proof. intros H _. replace (p + 1 - 1) with p by lia. exact H. Qed.
Lemma nc_next x p : NF x p -> NC x (p + 1).
Proof. intros H L A _. specialize (H ltac:(lia)). replace (p + 1 - 2) with (p - 1) in A by lia. rewrite A in H. discriminate H. Qed.
Lemma invs_nl x M M' p : nl M = nl M' -> InvS x M p -> InvS x M' p.
Proof.
  intros E (A & B & D). split; [exact A|]. split; [exact B|].
  destruct M as [L|L| | |], M' as [L'|L'| | |]; try (destruct L); try (destruct L'); try discriminate E; exact D.
Qed.

Local Ltac sf := cbn [fst snd s_pi s_st s_sk s_sol sadv sset ssol sterm] in *.
Local Ltac facts x i := let T := fresh "T" in let N := fresh "N" in pose proof (eol_cls x i) as (T & N).

(** One step of the scan. *)
Lemma invs_step x M t : Starts x -> 0 <= s_pi t < nb x -> InvS x M (s_pi t) ->
  let r := sstep x M t in
  match fst r with SEnd | SBad => True | SOod => InvS x (slabel (Z.to_nat (s_st (snd r)))) (s_pi (snd r)) | M' => InvS x M' (s_pi (snd r)) end.
Proof.
  intros St Hp (P0 & HN & HL). cbv zeta. unfold Starts in St.
  assert (Nxt : sgn x (s_pi t) <> 10 \/ NC x (s_pi t) -> NL x (s_pi t + 1)) by exact (nl_step x (s_pi t) HN).
  pose proof (eol_cls x (s_pi t)) as (T16 & Tn).
  assert (Q : (nb x <=? s_pi t) = false) by (apply Z.leb_gt; lia).
  assert (HB : M = SQ RqBefore -> eolb (sgn x (s_pi t)) = false) by (intros ->; cbn [lab_inv] in HL; rewrite HL; exact St).
  destruct M as [L|L| | |]; [destruct L|destruct L| | |]; try exact I; cbn [lab_inv] in HL; try contradiction;
    cbv [sstep seol suri2 sval2 seat]; cbv zeta; change (srej 512) with true; change (srej 1024) with true; change (srej 2) with true; rewrite ?Q, ?T16; cbn [negb andb]; rewrite ?andb_true_r.
  all: destruct (eolb (sgn x (s_pi t))) eqn:Eo;
    [try discriminate (HB eq_refl); destruct (Tn eq_refl) as (N32 & N8 & N64 & Nu & Nr); rewrite ?N32, ?N8, ?N64, ?Nu, ?Nr|clear Tn; pose proof (proj1 (eolb_no _) Eo) as (Ne1 & Ne2)]; cbn [negb andb orb].
  all: cases_if; sf; try exact I; try discriminate; try congruence.
  all: try change (Z.to_nat 2) with 2%nat; try change (Z.to_nat 3) with 3%nat; try change (Z.to_nat 4) with 4%nat; try change (Z.to_nat 5) with 5%nat; try change (Z.to_nat 6) with 6%nat; try change (Z.to_nat 7) with 7%nat;
    try change (Z.to_nat 17) with 17%nat; try change (Z.to_nat 19) with 19%nat; try change (Z.to_nat 20) with 20%nat; try change (Z.to_nat 21) with 21%nat; try change (Z.to_nat 22) with 22%nat; try change (Z.to_nat 23) with 23%nat; try change (Z.to_nat 24) with 24%nat; try change (Z.to_nat 25) with 25%nat.
  all: try (exfalso; match goal with E : sgn _ _ = 58 |- _ => rewrite E in Eo; discriminate Eo end).
  all: split; [lia|]; cbn [slabel lab_inv].
  all: split; [first [exact HN|apply Nxt; first [left; congruence|right; first [exact HL|exact (nf_nc _ _ HL)]]]|first [exact I|exact HL|exact (nf_nc _ _ HL)|exact (nf_next _ _ Eo)|exact (nc_next _ _ HL)|intros Z0; lia]].
Qed.
Lemma scan_bound x M t : 0 <= s_pi t < nb x -> 0 <= s_pi (snd (sstep x M t)).
Proof. intros Hp. destruct M as [L|L| | |]; [destruct L|destruct L| | |]; cbv [sstep seol suri2 sval2 seat]; cbv zeta; cases_if; sf; lia. Qed.
Lemma scan_waits x n : Starts x -> forall M t t', 0 <= s_pi t < nb x -> sterm M = false -> InvS x M (s_pi t) -> srun x n M t = (SOod, t') ->
  InvS x (slabel (Z.to_nat (s_st t'))) (s_pi t').
Proof.
  intros St. induction n as [|n IH]; intros M t t' Hp T I E; [cbn in E; injection E as -> _; discriminate T|]. cbn [srun] in E. rewrite T in E.
  pose proof (invs_step x M t St Hp I) as J. pose proof (scan_bound x M t Hp) as P0. destruct (sstep_bound x M t (proj2 Hp)) as (_ & B). cbv zeta in J.
  destruct (sstep x M t) as [M1 t1]. cbn [fst snd] in *. destruct (sterm M1) eqn:T1.
  - rewrite srun_term in E by exact T1. injection E as -> ->. exact J.
  - apply (IH M1 t1 t' (conj P0 (B eq_refl)) T1); [|exact E]. destruct M1; try discriminate T1; exact J.
Qed.

(** More octets behind change nothing before. *)
Lemma sgn_ext x a i : 0 <= i < nb x -> sgn (x ++ a) i = sgn x i.
Proof. exact (sgn_app x a i). Qed.
Lemma invs_ext x a M p : p <= nb x -> InvS x M p <-> InvS (x ++ a) M p.
Proof.
  intros Lp.
  assert (A1 : NL x p <-> NL (x ++ a) p) by (split; intros H j J0 J1 (A & B & D); apply (H j J0 J1); repeat split; [rewrite <- A|rewrite <- B|rewrite <- D|rewrite <- A|rewrite <- B|rewrite <- D]; (symmetry; apply sgn_ext; lia) || (apply sgn_ext; lia)).
  assert (A2 : NC x p <-> NC (x ++ a) p) by (split; intros H L A B; apply (H L); [rewrite <- A|rewrite <- B|rewrite <- A|rewrite <- B]; (symmetry; apply sgn_ext; lia) || (apply sgn_ext; lia)).
  assert (A3 : NF x p <-> NF (x ++ a) p) by (split; intros H L; rewrite <- (H L); [|symmetry]; f_equal; apply sgn_ext; lia).
  unfold InvS. rewrite A1. destruct M as [L|L| | |]; [destruct L|destruct L| | |]; cbn [lab_inv]; rewrite ?A2, ?A3; tauto.
Qed.

(** ** The whole machine *)
Section STOP.
Variables (g : mcfg) (P : mpost).
Hypothesis OK : mcfg_ok g.
Hypothesis Fl : m_fl g = FL0.
Local Notation hnum := (m_hnum g).
Local Notation cc := (m_cc g).
Local Notation Z0' := Int64.zero.
Local Notation S0 := (rq0 (m_fl g) (m_fo g) (m_fx g)).
Local Notation Hwf := (mo_wf g OK).
Local Notation Hlen := (mo_len g OK).
Local Notation hr sk n := (hrun hnum Int.zero RULES sk cc n).
Local Notation hcmp sk := (hcomplete cc sk RULES Int.zero hnum).

Lemma rq_invs x n : Starts x -> forall L s, INV x L s -> term L = false -> InvS x (SQ L) (pi s) ->
  let r := mrun x hnum RULES n L s in (term (fst r) = false -> InvS x (SQ (fst r)) (pi (snd r))) /\ (fst r = HdrFirst -> InvS x (SH HdrFirst') (pi (snd r))).
Proof.
  intros St. induction n as [|n IH]; intros L s I T J; cbv zeta; cbn [mrun]; [cbn [fst snd]; split; [auto|intros ->; discriminate T]|]. rewrite T.
  assert (W : 0 <= pi s < nb x) by (destruct I as (W & _); unfold WF in W; lia).
  assert (Q : let r := rstep x hnum RULES L s in (term (fst r) = false -> InvS x (SQ (fst r)) (pi (snd r))) /\ (fst r = HdrFirst -> InvS x (SH HdrFirst') (pi (snd r)))).
  { destruct (lbl_eq_dec L RqLineEnd) as [->|NL0].
    - destruct J as (P0 & HN & HL). cbn [lab_inv] in HL. cbv [rstep eat]. cbv zeta. cases_if; cbn [fst snd term pi set_pi set_st]; (split; [discriminate|]); intros K; try discriminate K.
      split; [lia|]. split; [apply nl_step; [exact HN|right; exact HL]|exact Logic.I].
    - set (t := mkSs 0 (pi s) 0 0). pose proof (sim_rq g x L s t T NL0 eq_refl) as S. cbv zeta in S |- *. pose proof (invs_step x (SQ L) t St W J) as K. cbv zeta in K.
      destruct S as [(S1 & S2 & _)|(S1 & S2 & S3)]; [split; [congruence|intros E; contradiction]|]. rewrite S1, S3 in K. split; [intros _; exact K|intros E; rewrite E in S2; discriminate S2]. }
  cbv zeta in Q. pose proof (inv_step x hnum RULES L s T I) as I'. cbv zeta in I'. destruct (rstep x hnum RULES L s) as [L1 s1]. cbn [fst snd] in *.
  destruct (term L1) eqn:T1; [rewrite mrun_term by exact T1; cbn [fst snd]; rewrite T1; split; [discriminate|exact (proj2 Q)]|].
  exact (IH L1 s1 (I' eq_refl) T1 (proj1 Q eq_refl)).
Qed.

Lemma hd_invs x sk0 n : Starts x -> forall L X s, HINV sk0 hnum L X s -> hagree x X (hpi s) -> InvS x (SH L) (hpi s) ->
  let r := hr sk0 n L X s in hbad (fst (fst r)) = false -> fst (fst r) <> HOod -> InvS x (SH (fst (fst r))) (hpi (snd (fst r))).
Proof.
  intros St. induction n as [|n IH]; intros L X s H A J; cbv zeta; intros B N; [exact J|].
  destruct (hstop L) eqn:Es; [rewrite hrun_stop by exact Es; exact J|]. pose proof (hinv_pos hnum sk0 _ _ _ Es H) as W. destruct (hstop_cases _ Es) as [E|E].
  - rewrite hrun_S in * by exact E. rewrite (hstep_agree sk0 L x X s E ltac:(lia) A) in *.
    assert (Nx : nb X = nb x) by exact (proj1 (agree_rd _ _ _ A)). set (t := mkSs 0 (hpi s) 0 (sk0 + hsol s)).
    pose proof (sim_hd x sk0 L s t E eq_refl ltac:(cbn; lia) ltac:(cbn; lia)) as S. pose proof (invs_step x (SH L) t St ltac:(cbn; lia) J) as K. cbv zeta in S, K.
    pose proof (hinv_step sk0 RULES Int.zero hnum L X s E H) as H'. rewrite (hstep_agree sk0 L x X s E ltac:(lia) A) in H'.
    destruct S as [S|[S|(S1 & S2 & _)]].
    + rewrite hrun_stop in B by (destruct (fst (hstep x sk0 RULES Int.zero L s)); try discriminate S; reflexivity). cbn [fst] in B. congruence.
    + rewrite hrun_stop in N by (rewrite S; reflexivity). cbn [fst] in N. contradiction.
    + rewrite S1, S2 in K. apply IH; [exact H'| |exact K|exact B|exact N]. eapply agree_le; [exact A|apply hstep_mono].
  - subst L. rewrite hrun_C in *. destruct (hcmp_shape g OK sk0 X s H) as [Bd|(X' & s0 & P0 & A' & E & _)].
    + rewrite hrun_stop in B by (destruct (fst (fst (hcmp sk0 X s))); try discriminate Bd; reflexivity). cbn [fst] in B. congruence.
    + pose proof (hinv_cmp sk0 RULES Int.zero hnum cc Hwf Hlen X s H) as H'. rewrite E in *. cbn [fst snd] in *.
      assert (A2 : hagree x X' (hpi s)) by (destruct A as (A1 & A2), A' as (B1 & B2); split; [congruence|intros i Hi; rewrite B2, A2 by lia; reflexivity]).
      destruct (agree_rd _ _ _ A2) as (Nx & Rs & Rc & _). destruct J as (J0 & HN & _).
      assert (K : fst (htail sk0 X' s0) = HOod \/ (hpi s <= hpi (snd (htail sk0 X' s0)) /\ InvS x (SH (fst (htail sk0 X' s0))) (hpi (snd (htail sk0 X' s0))))).
      { unfold htail. cbv zeta. cbn [hpi hset_sol]. rewrite P0, Rs, Rc. cases_if; cbn [fst snd hpi hset_sol hset_pi hset_st]; rewrite ?P0; try (left; reflexivity); right; (split; [lia|]); (split; [lia|]); (split; [first [exact HN|apply nl_step; [exact HN|left; lia]]|exact Logic.I]). }
      destruct K as [K|(Le & K)]; [rewrite hrun_stop in N by (rewrite K; reflexivity); cbn [fst] in N; contradiction|].
      apply IH; [exact H'|eapply agree_le; [exact A2|exact Le]|exact K|exact B|exact N].
Qed.

Lemma at_invs x M t : 0 < nb x -> Starts x -> At g x M t -> InvS x M (s_pi t).
Proof.
  intros Hx St. destruct (inv0 g x Hx) as [I1 I2].
  assert (J0 : InvS x (SQ RqBefore) (pi S0)) by (split; [cbn; lia|]; split; [intros j; cbn; lia|reflexivity]).
  intros [(n & L & s & EM & T & E & Ep)|(n1 & s1 & n2 & L & s & X & EM & B & N & E1 & E2 & Ep & _)]; rewrite Ep; apply (invs_nl x _ _ _ (eq_sym EM)).
  - pose proof (proj1 (rq_invs x n St _ _ I1 eq_refl J0)) as K. rewrite E in K. exact (K T).
  - pose proof (proj2 (rq_invs x n1 St _ _ I1 eq_refl J0)) as K. rewrite E1 in K. cbn [fst snd] in K. specialize (K eq_refl).
    pose proof (hsof_inv g x s1 (proj1 (rq_inv g x n1 _ _ Hx E1))) as Hh.
    pose proof (hd_invs x (sk s1) n2 St _ _ _ Hh ltac:(split; auto) K) as Q. cbv zeta in Q. rewrite E2 in Q. exact (Q B N).
Qed.

(** ** The calls *)

Import HapFV.HapState HapFV.HapInc.
(** The first call, and the parse after [restart]: where it waits. *)
Lemma fresh_at x n1 n2 s' b : 0 < nb x -> to_in P (WBUF g x n1 n2) (HW g x n1 n2) = Some (InWait _ s' b) ->
  Z.of_nat (sv_next _ s') = nb x /\ (sv_st _ s' = O \/ forall a, a <> [] -> At g (x ++ a) (slabel (sv_st _ s')) (sstart (sv_st _ s') (sv_next _ s'))).
Proof.
  intros Hx H. destruct (to_in_wait _ _ _ _ _ H) as (rv & w & p & fl' & cl & bl & l & E & -> & _). clear H.
  assert (Pw : p = nb x). { rewrite <- (set_id g OK Fl) in E. exact (proj1 (loud_wait g OK FL0 x n1 n2 rv w p fl' cl bl l fl_ok0 Hx E)). }
  cbn [sv_next sv_st]. split; [lia|]. destruct (Nat.eq_dec (Z.to_nat w) 0) as [W0|W0]; [left; exact W0|right]. intros a Ha.
  assert (Hxa : 0 < nb (x ++ a)) by (rewrite nb_app; pose proof (nb_pos a); lia).
  unfold HW, WRES in E. destruct (inv0 g x Hx) as [I1 I2]. destruct (mrun x hnum RULES n1 RqBefore S0) as [L1 s1] eqn:E1. destruct L1; try discriminate E.
  - assert (E1' : mrun (x ++ a) hnum RULES n1 RqBefore S0 = (HdrFirst, s1)).
    { rewrite (mrun_ext hnum RULES x a n1 RqBefore S0 I1); [exact E1|right; rewrite E1; discriminate]. }
    pose proof (hsof_inv g x s1 (proj1 (rq_inv g x n1 _ _ Hx E1))) as Hh.
    destruct (hr (sk s1) n2 HdrFirst' x (hs_of Z0' Z0' s1)) as [[L2 s2] X2] eqn:E2. destruct L2; try discriminate E.
    + destruct (lstep cc RULES hnum (sl s1) X2 s2) as [L3 s3| |st3 s3 tbl3] eqn:E3; [|discriminate|discriminate].
      destruct (lstep_out _ _ _ _ _ _ _ _ E3) as [-> | ->]; discriminate.
    + injection E as _ <- <- _ _ _ _.
      destruct (hr_ood g OK (sk s1) a n2 Ha _ _ _ _ _ Hh eq_refl E2) as (n' & L' & s'' & X' & R & B & N & EL & Ep).
      right. exists n1, s1, n', L', s'', X'. rewrite (proj1 (slabel_nl _)), EL. repeat (split; [auto; fail|]). cbn [sstart s_pi s_sk s_sol].
      split; [lia|]. pose proof (hinv_sol g _ _ _ _ (proj1 (hd_inv g OK (x ++ a) n1 s1 n' L' s'' X' Hxa E1' R B)) B N). lia.
  - destruct (lstep cc RULES hnum (sl s1) x _) as [L3 s3| |st3 s3 tbl3] eqn:E3; [|discriminate|discriminate].
    destruct (lstep_out _ _ _ _ _ _ _ _ E3) as [-> | ->]; discriminate.
  - injection E as _ <- <- _ _ _ _. destruct (mr_ood g x a n1 Ha _ _ _ I1 eq_refl E1 ltac:(intros Q; rewrite Q in W0; exact (W0 eq_refl))) as (n' & L' & s'' & R & [(T & EL)|(-> & EL)] & Ep).
    + left. exists n', L', s''. rewrite (proj1 (slabel_nl _)), EL. cbn [sstart s_pi]. repeat (split; [auto; fail|]). lia.
    + right. exists n', s'', O, HdrFirst', (hs_of Z0' Z0' s''), (x ++ a). rewrite EL. repeat (split; [try reflexivity; try discriminate; exact R|]).
      cbn [sstart s_pi s_sk s_sol hs_of hpi hsol]. split; [lia|].
      destruct (hd_inv g OK (x ++ a) n' s'' O HdrFirst' (hs_of Z0' Z0' s'') (x ++ a) Hxa R eq_refl eq_refl) as (Q & _). pose proof (hinv_sol g _ _ _ _ Q eq_refl ltac:(discriminate)). cbn [hs_of hsol] in *. lia.
Qed.

(** What is saved between the calls of a quiet run. *)
Definition Good (s : isave int) (h : HapFV.HapOct.octs) : Prop :=
  (sv_st _ s = O /\ sv_next _ s = O) \/ (0 < nb (map o2b h) /\ InvS (map o2b h) (slabel (sv_st _ s)) (Z.of_nat (sv_next _ s))).

Lemma quiet_good h s : Quiet _ (mach_inc g P) Kq0 h s -> (h <> [] -> Starts (map o2b h)) -> Good s h.
Proof.
  intros Q. induction Q as [b|h s d Q IH|h s s' Q IH Hc K']; intros St; [left; split; reflexivity| |].
  - pose proof (inc_account _ _ _ (mach_inc_ok g P OK) _ (quiet_run _ _ _ _ _ Q)) as (I & _). cbn [mach_inc is_inv ip_sv ip_buf] in I. destruct I as (_ & In & _).
    destruct h as [|c h].
    { cbn [length] in In. destruct (IH ltac:(congruence)) as [G|(G & _)]; [left; exact G|]. cbn in G. lia. }
    destruct (IH ltac:(intros _; exact (St ltac:(discriminate)))) as [G|(G & J)]; [left; exact G|right]. rewrite map_app.
    split; [rewrite nb_app; pose proof (nb_pos (map o2b d)); lia|]. apply invs_ext; [rewrite nb_map; lia|exact J].
  - specialize (IH St). pose proof (quiet_sync g P OK Fl _ _ Q) as (I & K & _). pose proof (quiet_sync g P OK Fl _ _ (QWait _ _ _ _ _ _ Q Hc K')) as (I' & _ & _). cbn [mach_inc is_call] in Hc.
    assert (NE : (sv_next _ s < length h)%nat -> h <> []) by (intros Hn ->; cbn in Hn; lia).
    assert (FW : h <> [] -> forall fl n1 n2, fl = FL0 -> to_in P (WBUF (set_fl g fl) (map o2b h) n1 n2) (HW (set_fl g fl) (map o2b h) n1 n2) = Some (InWait _ s' h) -> Good s' h).
    { intros Hne fl n1 n2 -> H. rewrite (set_id g OK Fl) in H. pose proof (ne_nb h Hne) as Hx. destruct (fresh_at _ n1 n2 s' h Hx H) as (F1 & F2).
      right. split; [exact Hx|]. set (x := map o2b h) in *. set (a := [Byte.zero]).
      assert (Hxa : 0 < nb (x ++ a)) by (rewrite nb_app; pose proof (nb_pos a); lia).
      assert (Sa : Starts (x ++ a)) by (unfold Starts; rewrite sgn_ext by lia; exact (St Hne)).
      apply (invs_ext x a); [lia|]. destruct F2 as [F2|F2].
      - exfalso. destruct I' as (_ & _ & L0 & _). destruct (L0 F2) as (_ & (_ & n & Ld)). fold x in Ld. specialize (Ld a ltac:(rewrite nb_app; unfold a, nb in *; cbn [length] in *; lia)).
        cbn [leadl] in Ld. rewrite (ok_q0 _ (proj1 (L0 F2)) K') in Ld. rewrite <- Fl in Ld.
        assert (A : At g (x ++ a) (SQ RqBefore) (mkSs 0 (Z.of_nat (sv_next _ s')) 0 0)) by (left; exists n, RqBefore; eexists; split; [reflexivity|]; split; [reflexivity|]; split; [exact Ld|reflexivity]).
        destruct (at_invs _ _ _ Hxa Sa A) as (_ & _ & Z0). cbn [lab_inv s_pi] in Z0. lia.
      - exact (at_invs _ _ _ Hxa Sa (F2 a ltac:(discriminate))). }
    remember (InWait int s' h) as r eqn:Er. destruct Hc as [Hn|r Hn Hs Hp|n t Hn Hs E|n t Hn Hs E|n t r Hn Hs E Hp].
    + injection Er as <-. exact IH.
    + subst r. destruct (first_begins g s h I Hn Hs) as (Bg & F). apply (mpass_iff g P _ _ _ _ Bg) in Hp. destruct Hp as (n1 & n2 & Hp).
      exact (FW (NE Hn) _ n1 n2 (ok_q0 _ F K) Hp).
    + injection Er as <-. destruct IH as [(G & _)|(G & J)]; [contradiction|]. right. split; [exact G|]. cbn [sv_st sv_next].
      assert (Hp : 0 <= s_pi (sstart (sv_st _ s) (sv_next _ s)) < nb (map o2b h)) by (cbn [sstart s_pi]; rewrite nb_map; lia).
      assert (T : sterm (slabel (sv_st _ s)) = false).
      { destruct (sterm (slabel (sv_st _ s))) eqn:T; [|reflexivity]. rewrite srun_term in E by exact T. injection E as E _. destruct (slabel_nl (sv_st _ s)) as (_ & _ & N). contradiction. }
      pose proof (scan_waits _ n (St (NE Hn)) _ _ _ Hp T J E) as (P0 & R). rewrite Z2Nat.id by exact P0. split; assumption.
    + discriminate Er.
    + subst r. apply (mpass_iff g P _ _ _ _ (scan_begins g s h n t I Hn Hs E)) in Hp. destruct Hp as (n1 & n2 & Hp). exact (FW (NE Hn) _ n1 n2 K Hp).
Qed.

(** The saved position is not past the first empty line. *)
Definition LFCRLF : HapFV.HapOct.octs := [Init.Byte.x0a; Init.Byte.x0d; Init.Byte.x0a].
Theorem mach_stops h s c r X Y : Quiet _ (mach_inc g P) Kq0 h s -> h = c :: r -> c <> Init.Byte.x0d -> c <> Init.Byte.x0a -> h = X ++ LFCRLF ++ Y -> (sv_next _ s < length X + 3)%nat.
Proof.
  intros Q Eh C1 C2 E. assert (St : Starts (map o2b h)).
  { rewrite Eh. unfold Starts, sgn, bat. cbn [map Z.to_nat nth]. destruct c; try reflexivity; congruence. }
  destruct (quiet_good _ _ Q (fun _ => St)) as [(_ & ->)|(_ & (_ & HN & _))]; [lia|].
  destruct (Nat.lt_ge_cases (sv_next _ s) (length X + 3)) as [L|L]; [exact L|exfalso]. apply (HN (Z.of_nat (length X)) ltac:(lia) ltac:(lia)).
  assert (R : forall k, (k < 3)%nat -> sgn (map o2b h) (Z.of_nat (length X) + Z.of_nat k) = Byte.signed (o2b (nth k LFCRLF Init.Byte.x00))).
  { intros k Lk. unfold sgn, bat. replace (Z.to_nat (Z.of_nat (length X) + Z.of_nat k)) with (length (map o2b X) + k)%nat by (rewrite length_map; lia).
    rewrite E, map_app, app_nth2_plus, map_app, app_nth1 by (rewrite length_map; exact Lk). change Byte.zero with (o2b Init.Byte.x00). rewrite map_nth. reflexivity. }
  split; [rewrite <- (Z.add_0_r (Z.of_nat (length X))); exact (R 0%nat ltac:(lia))|]. split; [exact (R 1%nat ltac:(lia))|exact (R 2%nat ltac:(lia))].
Qed.
End STOP.
