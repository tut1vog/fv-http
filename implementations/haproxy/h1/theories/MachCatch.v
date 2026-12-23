(** * IV127: when nothing was rewritten, a resumed call finishes when one
    call would

    [MachInc.mach_inc_ok] says that a call that finishes gives the result
    of a whole parse of the buffer.  This file proves the converse on the
    runs of [HapInc.Quiet], whose waiting calls left the buffer as it was
    and saved no flag that a later parse reads ([Kq0]): if one call on the
    octets received finishes, so does the resumed call ([mach_catchup]).
    So on these runs a resumed call that waits is one where one call would
    not have finished either.  It may still be one that a single call
    would have refused ([MachIncWit.delayed]).

    The proof follows the silent scan along the run of the whole machine:
    [At x M t] says that the whole machine, started afresh on [x], comes to
    the label [M] at the position of [t]; each step of the scan is a step
    of the machine ([at_step]) unless the machine does not finish on [x]
    at all ([NoDone]).

    [mcall_total] and [mcall_fun]: from a state and a buffer that meet
    [minvar], which holds between the calls of every run, a call gives a
    result, and only one.  This is about the relation [mcall], not about
    the C function, and says nothing of whether a request ever finishes.
    [mcall_cnt] (IV128): the same calls whatever the counters of
    [http_hdng_chk] hold. *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Lib Ist Callee Mach RqBase RqRun MachH MachC HdBase HdCBase HdC UriM MachL HdRunM HdRun H1Run H1Main MachExt MachRun MachSim MachStage MachCnt MachInc.
From HapFV Require HapOct HapState HapInc.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The scan ends *)
Definition srank (M : slab) : Z :=
  match M with
  | SQ L => match L with
            | RqBefore => 9 | RqMeth => 8 | RqMethSp => 7 | RqUri | RqUri2 => 6 | RqUriSp => 5 | RqVer => 4
            | Req09Uri | Req09UriE | Req09Ver => 3 | RqLineEol => 2 | _ => 1 end
  | SH L => match L with
            | HdrL1Sp => 6 | HdrVal | HdrVal2 => 5 | HdrL1Lws | HdrL2Lws => 4 | Complete | HdrFirst' => 3 | HdrL2Lf | HdrL1Lf => 2 | _ => 1 end
  | _ => 0
  end.
Local Ltac sf := cbn [fst snd s_pi s_st s_sk s_sol sadv sset ssol sterm srank] in *.

Lemma sstep_down x M t : sterm M = false ->
  sterm (fst (sstep x M t)) = false -> 10 * (nb x - s_pi (snd (sstep x M t))) + srank (fst (sstep x M t)) < 10 * (nb x - s_pi t) + srank M.
Proof.
  intros T. destruct M as [L|L| | |]; try discriminate T; destruct L; cbv [sstep seol suri2 sval2 seat]; cbv zeta;
    change (srej 512) with true; cases_if; sf; intros K; try discriminate; lia.
Qed.
Lemma sstep_bound x M t : s_pi t < nb x -> s_pi (snd (sstep x M t)) <= nb x /\ (sterm (fst (sstep x M t)) = false -> s_pi (snd (sstep x M t)) < nb x).
Proof.
  intros T. destruct M as [L|L| | |]; [destruct L|destruct L| | |]; cbv [sstep seol suri2 sval2 seat]; cbv zeta; cases_if; sf; (split; [lia|]); intros K; try discriminate K; lia.
Qed.
Lemma srun_total x m : forall M t, s_pi t < nb x -> 10 * (nb x - s_pi t) + srank M < Z.of_nat m -> exists n, sterm (fst (srun x n M t)) = true.
Proof.
  induction m as [|m IH]; intros M t Hp H.
  - assert (0 <= srank M) by (destruct M as [L|L| | |]; [destruct L|destruct L| | |]; cbn; lia). lia.
  - destruct (sterm M) eqn:T; [exists O; exact T|]. pose proof (sstep_down x M t T) as D. destruct (sstep_bound x M t Hp) as (_ & B).
    destruct (sterm (fst (sstep x M t))) eqn:T'.
    + exists 1%nat. cbn [srun]. rewrite T. destruct (sstep x M t). exact T'.
    + specialize (D eq_refl). specialize (B eq_refl). destruct (sstep x M t) as [M' t'] eqn:E. cbn [fst snd] in *.
      destruct (IH M' t' B ltac:(lia)) as (n & Hn). exists (S n). cbn [srun]. rewrite T, E. exact Hn.
Qed.

(** [case H1_MSG_RQURI] and [http_msg_rquri2] do the same with an octet at
    hand, and so do [H1_MSG_HDR_VAL] and [http_msg_hdr_val2]; a wait at the
    second is saved as the first. *)
Definition nl (M : slab) : slab := match M with SQ RqUri2 => SQ RqUri | SH HdrVal2 => SH HdrVal | _ => M end.
Lemma sstep_nl x M M' t : s_pi t < nb x -> nl M = nl M' -> sstep x M t = sstep x M' t.
Proof.
  intros Hp E. assert (H : forall N, sstep x (nl N) t = sstep x N t).
  { intros N. assert (Q : (nb x <=? s_pi t) = false) by (apply Z.leb_gt; lia).
    destruct N as [L|L| | |]; [destruct L|destruct L| | |]; try reflexivity; cbn [nl sstep]; rewrite Q; reflexivity. }
  rewrite <- (H M), <- (H M'), E. reflexivity.
Qed.

(** A scan of a buffer that got longer. *)
Lemma sstep_ext c a M t : 0 <= s_pi t < nb c -> a <> [] -> sterm M = false ->
  match fst (sstep c M t) with
  | SOod => s_pi (snd (sstep c M t)) = nb c /\ (s_st (snd (sstep c M t)) = 0 \/
      exists M' t', sstep (c ++ a) M t = (M', t') /\ nl M' = slabel (Z.to_nat (s_st (snd (sstep c M t)))) /\ s_pi t' = nb c)
  | _ => sstep (c ++ a) M t = sstep c M t
  end.
Proof.
  intros Hp Ha HT. pose proof (nb_app c a) as Hn. assert (Hp2 : 0 < nb a) by (destruct a; [congruence|unfold nb; cbn [length]; lia]).
  assert (Hc : forall k, cls (c ++ a) (s_pi t) k = cls c (s_pi t) k) by (intros k; apply cls_app; lia).
  assert (Hs : sgn (c ++ a) (s_pi t) = sgn c (s_pi t)) by (apply sgn_app; lia).
  assert (Hb : bat (c ++ a) (s_pi t) = bat c (s_pi t)) by (apply bat_app; lia).
  assert (Hq : (nb (c ++ a) <=? s_pi t) = false) by (apply Z.leb_gt; lia).
  assert (Hq2 : (nb c <=? s_pi t) = false) by (apply Z.leb_gt; lia).
  assert (Hq3 : (s_pi t + 1 <? nb (c ++ a)) = true) by (apply Z.ltb_lt; lia).
  destruct M as [L|L| | |]; [destruct L|destruct L| | |]; try discriminate HT; cbv [sstep seol suri2 sval2 seat]; cbv zeta; rewrite ?Hc, ?Hs, ?Hb, ?Hq, ?Hq2; sf; rewrite ?Hq3;
    cases_if; sf; try reflexivity; (split; [lia|]); try (left; reflexivity); right; do 2 eexists; (split; [reflexivity|split; [reflexivity|sf; lia]]).
Qed.

Lemma srun_ext c a n : forall M t, 0 <= s_pi t < nb c -> a <> [] -> sterm M = false -> forall t', srun c n M t = (SOod, t') -> s_st t' <> 0 ->
  exists n' M' t'', srun (c ++ a) n' M t = (M', t'') /\ nl M' = slabel (Z.to_nat (s_st t')) /\ s_pi t'' = nb c.
Proof.
  induction n as [|n IH]; intros M t Hp Ha HT t' H H0; [cbn in H; injection H as -> _; discriminate HT|]. cbn [srun] in H. rewrite HT in H.
  pose proof (sstep_ext c a M t Hp Ha HT) as E. destruct (sstep_bound c M t ltac:(lia)) as (_ & B).
  assert (P0 : s_pi t <= s_pi (snd (sstep c M t))).
  { destruct M as [L|L| | |]; [destruct L|destruct L| | |]; cbv [sstep seol suri2 sval2 seat]; cbv zeta; cases_if; sf; lia. }
  destruct (sstep c M t) as [M1 t1] eqn:E1. cbn [fst snd] in *. destruct (sterm M1) eqn:T1.
  - rewrite srun_term in H by exact T1. injection H as -> ->. destruct E as (Hq & [E|(M2 & t2 & E & Q)]); [contradiction|].
    exists 1%nat, M2, t2. cbn [srun]. rewrite HT, E. auto.
  - specialize (B eq_refl). assert (E' : sstep (c ++ a) M t = (M1, t1)) by (destruct M1; try discriminate T1; exact E).
    destruct (IH M1 t1 ltac:(lia) Ha T1 t' H H0) as (n' & M2 & t2 & K & Q). exists (S n'), M2, t2. cbn [srun]. rewrite HT, E'. auto.
Qed.

(** ** The whole machine along the scan *)
Section CATCH.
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

Definition NoDone (x : list byte) : Prop := forall n1 n2 st p fl cl bl k tbl l, HW g x n1 n2 <> FDone st p fl cl bl k tbl l.

(** [X] is [x] from [p] on. *)
Definition hagree (x X : list byte) (p : Z) : Prop := length X = length x /\ forall i, p <= i -> bat X i = bat x i.
Lemma agree_rd x X p : hagree x X p -> nb X = nb x /\ sgn X p = sgn x p /\ (forall k, cls X p k = cls x p k) /\ bat X p = bat x p.
Proof.
  intros (L & H). split; [unfold nb; lia|]. specialize (H p ltac:(lia)). unfold sgn, cls. split; [rewrite H; reflexivity|]. split; [intros k; rewrite ?H; reflexivity|exact H].
Qed.
Lemma agree_le x X p q : hagree x X p -> p <= q -> hagree x X q.
Proof. intros (L & H) Hq. split; [exact L|]. intros i Hi. apply H. lia. Qed.

Lemma rplc_bat X p ys i : 0 <= p -> p + Z.of_nat (length ys) <= nb X -> p + Z.of_nat (length ys) <= i -> bat (rplc X p ys) i = bat X i.
Proof.
  intros H1 H2 H3. unfold rplc, bat, nb in *. rewrite app_nth2 by (rewrite length_firstn; lia). rewrite app_nth2 by (rewrite length_firstn; lia).
  rewrite length_firstn, nth_skipn. f_equal. lia.
Qed.

(** The line at [http_msg_complete_header]: an error, or a look at the next
    octet on a buffer that is the same from there on. *)
Definition hbad (L : hlbl) : bool := match L with HInvalid | HFull | HUnsup => true | _ => false end.
Lemma hchain_buf X s np nl vp vl : 0 <= vp -> 0 <= vl -> vp + vl <= nb X -> hagree X (dbuf (hchain cc RULES Int.zero X s np nl vp vl)) (vp + vl).
Proof.
  intros V1 V2 V3. unfold hchain. cbv zeta. assert (R : hagree X X (vp + vl)) by (split; auto).
  assert (Lv : Z.of_nat (length (MachC.sub X vp vl)) = vl) by (apply sub_len; unfold nb in *; lia).
  destruct (negb _ && _); [exact R|]. destruct (_ && _); [exact R|].
  destruct (ieqb _ s_te). { destruct (Int.lt _ _); [exact R|]. destruct (Int.eq _ _); exact R. }
  destruct (ieqb _ s_cl). { destruct (cl_c cc _ _ _ _ _ _) as [[[[[r bl] off] len] fo] fx]. destruct (Int.lt _ _); [exact R|]. destruct (Int.eq _ _); exact R. }
  destruct (ieqb _ s_conn).
  { pose proof (proj1 Hlen (MachC.sub X vp vl) (hflags s)) as Hy. destruct (conn_c cc _ _) as [[fl len] ys].
    destruct (Int64.eq _ _); cbn [dbuf]; (split; [apply rplc_len; lia|intros i Hi; apply rplc_bat; lia]). }
  destruct (ieqb _ s_upg).
  { pose proof (proj2 Hlen (MachC.sub X vp vl) (hflags s) RULES (hfound s) (hfixed s)) as Hy. destruct (upg_c cc _ _ _ _ _) as [[[[fl len] ys] fo] fx].
    destruct (Int64.eq _ _); cbn [dbuf]; (split; [apply rplc_len; lia|intros i Hi; apply rplc_bat; lia]). }
  destruct (negb _ && _); [|exact R]. destruct (hidx s =? -1); [destruct (auth_c cc _); exact R|].
  destruct (nth _ _ _) as [[[np' nl'] hp] hln]. destruct (negb _); [exact R|]. destruct (hharden RULES s 1) as [s0 r]. destruct r; exact R.
Qed.
Lemma hbody_buf X s np nl vp vl : 0 <= vp -> 0 <= vl -> vp + vl <= nb X -> hagree X (dbuf (hbody cc RULES Int.zero X s np nl vp vl)) (vp + vl).
Proof.
  intros V1 V2 V3. unfold hbody. cbv zeta. match goal with |- context [let '(_, _) := ?b in _] => destruct b as [s0 us] end.
  destruct us; [split; auto|]. apply hchain_buf; assumption.
Qed.

Lemma hcmp_shape sk0 X s : HINV sk0 hnum Complete X s ->
  hbad (fst (fst (hcmp sk0 X s))) = true \/
  exists X' s0, hpi s0 = hpi s /\ hagree X X' (hpi s) /\ hcmp sk0 X s = (fst (htail sk0 X' s0), snd (htail sk0 X' s0), X') /\
    forall a, HINV sk0 hnum Complete X s -> hcmp sk0 (X ++ a) s = (fst (htail sk0 (X' ++ a) s0), snd (htail sk0 (X' ++ a) s0), X' ++ a).
Proof.
  intros (HC & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5). pose proof HC as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4).
  unfold hcomplete. cbv zeta.
  pose proof (trim1_range sk0 X (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia)) as Hsov.
  pose proof (fun a => trim1_app sk0 X a (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia) ltac:(lia)) as T1.
  set (sov := trim1 sk0 X _ (hsov s) (heol s)) in *.
  pose proof (trim2_range sk0 X (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia)) as Heol.
  pose proof (fun a => trim2_app sk0 X a (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia) ltac:(lia)) as T2.
  set (eol := trim2 sk0 X _ (heol s) sov) in *.
  cbn [hhc hsol hcol hset_sov hset_eol]. destruct (Int.unsigned hnum <=? hhc s) eqn:Ef; [left; reflexivity|].
  set (s0 := hset_sov (hset_eol s eol) sov).
  pose proof (hbody_dinv RULES Int.zero cc Hwf X s0 (sk0 + hsol s) (hcol s - hsol s) (sk0 + sov) (eol - sov) ltac:(lia) ltac:(lia) ltac:(unfold nb in *; lia)) as D.
  pose proof (hbody_buf X s0 (sk0 + hsol s) (hcol s - hsol s) (sk0 + sov) (eol - sov) ltac:(lia) ltac:(lia) ltac:(lia)) as B.
  pose proof (fun a => proj1 (hbody_ext RULES Int.zero cc Hlen X a s0 (sk0 + hsol s) (hcol s - hsol s) (sk0 + sov) (eol - sov) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) C4)) as E.
  destruct (hbody cc RULES Int.zero X s0 (sk0 + hsol s) (hcol s - hsol s) (sk0 + sov) (eol - sov)) as [s' X'|s' X' [vp vl]|L s' X']; cbn [dinv dbuf dapp] in D, B, E.
  - right. exists X', s'. destruct D as (D & _). split; [exact D|]. split; [eapply agree_le; [exact B|lia]|]. split; [destruct (htail sk0 X' s'); reflexivity|].
    intros a _. rewrite T1, T2. fold s0. rewrite E. destruct (htail sk0 (X' ++ a) s'); reflexivity.
  - right. exists X', (hadd s' (sk0 + hsol s, hcol s - hsol s, vp, vl)). destruct D as (D & _). split; [exact D|]. split; [eapply agree_le; [exact B|lia]|].
    split; [destruct (htail sk0 X' _); reflexivity|].
    intros a _. rewrite T1, T2. fold s0. rewrite E. destruct (htail sk0 (X' ++ a) _); reflexivity.
  - left. destruct D as ([-> | ->] & _); reflexivity.
Qed.

(** Along a run of the header section. *)
Lemma hrun_agree x sk0 n : forall L X s, HINV sk0 hnum L X s -> hagree x X (hpi s) -> hbad (fst (fst (hr sk0 n L X s))) = false ->
  hagree x (snd (hr sk0 n L X s)) (hpi (snd (fst (hr sk0 n L X s)))).
Proof.
  induction n as [|n IH]; intros L X s H A Hb; [exact A|].
  destruct (hstop L) eqn:Es; [rewrite hrun_stop by exact Es; exact A|]. destruct (hstop_cases _ Es) as [E|E].
  - rewrite hrun_S in * by exact E. apply IH; [exact (hinv_step sk0 RULES Int.zero hnum L X s E H)| |exact Hb].
    eapply agree_le; [exact A|apply hstep_mono].
  - subst L. rewrite hrun_C in *. destruct (hcmp_shape sk0 X s H) as [B|(X' & s0 & P0 & A' & E & _)].
    + rewrite hrun_stop in Hb by (destruct (fst (fst (hcmp sk0 X s))); try discriminate B; reflexivity). cbn [fst] in Hb. congruence.
    + apply IH; [exact (hinv_cmp sk0 RULES Int.zero hnum cc Hwf Hlen X s H)| |exact Hb]. rewrite E. cbn [fst snd].
      assert (M : hpi s <= hpi (snd (htail sk0 X' s0))) by (rewrite <- P0; apply htail_mono).
      destruct A as (A1 & A2), A' as (B1 & B2). split; [congruence|]. intros i Hi. rewrite B2, A2 by lia. reflexivity.
Qed.

Lemma hr_app x sk0 n k : forall L s, hr sk0 (n + k) L x s = hr sk0 k (fst (fst (hr sk0 n L x s))) (snd (hr sk0 n L x s)) (snd (fst (hr sk0 n L x s))).
Proof.
  revert x. induction n as [|n IH]; intros x L s; [reflexivity|]. destruct (hstop L) eqn:Es; [rewrite (hrun_stop _ _ _ _ _ (S n)) by exact Es; cbn [fst snd]; rewrite !hrun_stop by exact Es; reflexivity|].
  cbn [Nat.add]. destruct (hstop_cases _ Es) as [E|E]; [rewrite !hrun_S by exact E; apply IH|subst L; rewrite !hrun_C; apply IH].
Qed.

(** A run that ends at [L], [s] is not one that finishes. *)
Lemma nd_rq x n L s : mrun x hnum RULES n RqBefore S0 = (L, s) -> term L = true -> L <> HdrFirst -> L <> LastLf -> NoDone x.
Proof.
  intros E T N1 N2 m1 m2 st p fl cl bl k tbl l H. unfold HW, WRES in H.
  assert (T1 : term (fst (mrun x hnum RULES m1 RqBefore S0)) = true).
  { destruct (mrun x hnum RULES m1 RqBefore S0) as [L1 s1]. destruct L1; try discriminate H; reflexivity. }
  assert (Q : mrun x hnum RULES m1 RqBefore S0 = (L, s)).
  { rewrite <- E, <- (mrun_more hnum RULES x m1 n _ _ T1), Nat.add_comm. apply mrun_more. rewrite E. exact T. }
  rewrite Q in H. destruct L; try discriminate H; congruence.
Qed.
Lemma nd_hd x n1 n2 s1 L s X : mrun x hnum RULES n1 RqBefore S0 = (HdrFirst, s1) -> hr (sk s1) n2 HdrFirst' x (hs_of Z0' Z0' s1) = (L, s, X) ->
  hstop L = true -> (L = LastLf' -> sgn X (hpi s) <> 10) -> NoDone x.
Proof.
  intros E1 E2 T N m1 m2 st p fl cl bl k tbl l H. unfold HW, WRES in H.
  assert (T1 : term (fst (mrun x hnum RULES m1 RqBefore S0)) = true).
  { destruct (mrun x hnum RULES m1 RqBefore S0) as [L1 s2]. destruct L1; try discriminate H; reflexivity. }
  assert (Q : mrun x hnum RULES m1 RqBefore S0 = (HdrFirst, s1)).
  { rewrite <- E1, <- (mrun_more hnum RULES x m1 n1 _ _ T1), Nat.add_comm. apply mrun_more. rewrite E1. reflexivity. }
  rewrite Q in H.
  assert (T2 : hstop (fst (fst (hr (sk s1) m2 HdrFirst' x (hs_of Z0' Z0' s1)))) = true).
  { destruct (hr (sk s1) m2 HdrFirst' x (hs_of Z0' Z0' s1)) as [[L2 s2] X2]. destruct L2; try discriminate H; reflexivity. }
  assert (Q2 : hr (sk s1) m2 HdrFirst' x (hs_of Z0' Z0' s1) = (L, s, X)).
  { rewrite <- E2, <- (hrun_more _ _ _ _ _ m2 n2 _ _ _ T2), Nat.add_comm. apply hrun_more. rewrite E2. exact T. }
  rewrite Q2 in H. destruct L; try discriminate H. unfold lstep in H. cbv zeta in H.
  unfold sgn, bat in N. rewrite (proj2 (Z.eqb_neq _ _) (N eq_refl)) in H. discriminate H.
Qed.

(** The whole machine, started afresh on [x], comes to the label [M] at the
    position of [t], and its current name begins no earlier. *)
Definition At (x : list byte) (M : slab) (t : ss) : Prop :=
  (exists n L s, nl M = nl (SQ L) /\ term L = false /\ mrun x hnum RULES n RqBefore S0 = (L, s) /\ s_pi t = pi s) \/
  (exists n1 s1 n2 L s X, nl M = nl (SH L) /\ hbad L = false /\ L <> HOod /\ mrun x hnum RULES n1 RqBefore S0 = (HdrFirst, s1) /\
      hr (sk s1) n2 HdrFirst' x (hs_of Z0' Z0' s1) = (L, s, X) /\ s_pi t = hpi s /\ s_sk t + s_sol t <= sk s1 + hsol s).

Lemma mrun_INV x n : forall L0 s0 L s, INV x L0 s0 -> mrun x hnum RULES n L0 s0 = (L, s) -> term L = false -> INV x L s.
Proof.
  induction n as [|n IH]; intros L0 s0 L s I E T; [cbn in E; injection E as <- <-; exact I|].
  cbn [mrun] in E. destruct (term L0) eqn:T0; [injection E as <- <-; congruence|]. pose proof (inv_step x hnum RULES L0 s0 T0 I) as J. cbv zeta in J.
  destruct (rstep x hnum RULES L0 s0) as [L1 s1]. cbn [fst snd] in J. destruct (term L1) eqn:T1; [rewrite mrun_term in E by exact T1; injection E as <- <-; congruence|].
  exact (IH L1 s1 L s (J eq_refl) E T).
Qed.
Lemma rq_inv x n L s : 0 < nb x -> mrun x hnum RULES n RqBefore S0 = (L, s) -> INV2 x L s /\ (term L = false -> INV x L s).
Proof.
  intros Hx E. destruct (inv0 g x Hx) as [I1 I2]. split; [pose proof (mrun_inv x hnum RULES n _ _ I1 I2) as J; cbv zeta in J; rewrite E in J; exact J|].
  exact (mrun_INV x n _ _ L s I1 E).
Qed.
Lemma hd_inv x n1 s1 n2 L s X : 0 < nb x -> mrun x hnum RULES n1 RqBefore S0 = (HdrFirst, s1) -> hr (sk s1) n2 HdrFirst' x (hs_of Z0' Z0' s1) = (L, s, X) ->
  hbad L = false -> HINV (sk s1) hnum L X s /\ hagree x X (hpi s).
Proof.
  intros Hx E1 E2 B. pose proof (hsof_inv g x s1 (proj1 (rq_inv x n1 _ _ Hx E1))) as Hh.
  pose proof (hrun_keep hnum Int.zero RULES (sk s1) cc Hwf Hlen n2 _ _ _ Hh) as (K & _). rewrite E2 in K. split; [exact K|].
  pose proof (hrun_agree x (sk s1) n2 HdrFirst' x (hs_of Z0' Z0' s1) Hh ltac:(split; auto)) as A. rewrite E2 in A. exact (A B).
Qed.

(** One step of the request line. *)
Lemma sim_rq x L s t : term L = false -> L <> RqLineEnd -> s_pi t = pi s ->
  let r := rstep x hnum RULES L s in let q := sstep x (SQ L) t in
  (term (fst r) = true /\ fst r <> HdrFirst /\ fst r <> LastLf) \/ (fst q = SQ (fst r) /\ term (fst r) = false /\ s_pi (snd q) = pi (snd r)).
Proof.
  intros T N E. destruct L; try discriminate T; try congruence; cbv [rstep rqline_eol rquri2 eat sstep seol suri2 seat]; cbv zeta; rewrite ?E; sf; rewrite ?E;
    repeat match goal with |- context [harden RULES ?a ?b ?k] =>
      let fo := fresh "fo" in let fx := fresh "fx" in let Eh := fresh "Eh" in destruct (harden_ret RULES a b k) as (fo & fx & Eh); rewrite Eh; clear Eh end;
    change (srej 2) with true; change (Int.eq (Int.and RULES (Int.repr 2)) Int.zero) with false; change (Int.eq Int.one Int.zero) with false; cbn [negb andb]; rewrite ?andb_true_r;
    cbn [pi st sl flags hc sk sol set_pi set_st set_sl set_sol set_flags set_hd sl_m sl_u sl_v sl_meth];
    cases_if; cbn [fst snd term pi st sl flags hc sk sol set_pi set_st set_sl set_sol set_flags set_hd]; sf;
    solve [left; repeat split; discriminate | right; repeat split; lia].
Qed.

(** One step of a header line. *)
Lemma sim_hd x sk0 L s t : hlab L = true -> s_pi t = hpi s -> s_sk t + s_sol t <= sk0 + hsol s -> s_pi t < nb x ->
  let r := hstep x sk0 RULES Int.zero L s in let q := sstep x (SH L) t in
  hbad (fst r) = true \/ fst r = HOod \/ (fst q = SH (fst r) /\ s_pi (snd q) = hpi (snd r) /\ s_sk (snd q) + s_sol (snd q) <= sk0 + hsol (snd r)).
Proof.
  intros T E Q Hp. destruct L; try discriminate T; cbv [hstep hval2 heat hharden sstep sval2 seat]; cbv zeta; rewrite ?E in *; sf; rewrite ?E in *;
    repeat match goal with |- context [harden RULES ?a ?b ?k] =>
      let fo := fresh "fo" in let fx := fresh "fx" in let Eh := fresh "Eh" in destruct (harden_ret RULES a b k) as (fo & fx & Eh); rewrite Eh; clear Eh end;
    change (srej 512) with true; change (srej 1024) with (negb (Int.eq (Int.and RULES (Int.repr 1024)) Int.zero));
    change (Int.eq (Int.and RULES (Int.repr 1024)) Int.zero) with false; change (Int.eq (Int.and RULES (Int.repr 512)) Int.zero) with false;
    change (Int.eq Int.zero (Int.repr 29)) with false; change (Int.eq (Int.and RULES (Int.repr 4)) Int.zero) with true; cbv iota;
    change (Int.eq Int.one Int.zero) with false; change (Int.eq Int.zero Int.zero) with true; cbn [negb andb]; rewrite ?andb_true_r;
    cbn [hpi hsol hcol hsov heol hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd];
    cases_if; cbn [fst snd hbad hpi hsol hcol hsov heol hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd]; sf;
    solve [left; reflexivity | right; left; reflexivity | exfalso; lia | right; right; repeat split; lia].
Qed.

Lemma lbl_eq_dec (a b : lbl) : {a = b} + {a <> b}. Proof. decide equality. Qed.
Lemma hlbl_eq_dec (a b : hlbl) : {a = b} + {a <> b}. Proof. decide equality. Qed.
Lemma hstep_agree sk0 L x X s : hlab L = true -> 0 <= hpi s -> hagree x X (hpi s) -> hstep X sk0 RULES Int.zero L s = hstep x sk0 RULES Int.zero L s.
Proof.
  intros HL _ A. destruct (agree_rd _ _ _ A) as (Nx & Rs & Rc & Rb). destruct L; try discriminate HL; cbv [hstep hval2 heat]; cbv zeta; rewrite ?Nx, ?Rs, ?Rc, ?Rb; try reflexivity.
Qed.

Local Ltac rds c a p Hn Ha := pose proof (nb_app c a) as Hn;
  assert (Ha : 0 < nb a) by (destruct a; [congruence|unfold nb; cbn [length]; lia]);
  rewrite ?(sgn_app c a p), ?(bat_app c a p), ?(cls_app c a p) by lia.
Lemma rstep_ood c a L s s' : a <> [] -> term L = false -> INV c L s -> rstep c hnum RULES L s = (Ood, s') ->
  st s' = 0 \/ exists L' s'', rstep (c ++ a) hnum RULES L s = (L', s'') /\
    ((term L' = false /\ nl (SQ L') = slabel (Z.to_nat (st s'))) \/ (L' = HdrFirst /\ slabel (Z.to_nat (st s')) = SH HdrFirst')) /\ pi s'' = nb c.
Proof.
  intros Ha T [W I]. unfold WF in W. pose proof (nb_app c a) as Hn. assert (Hp2 : 0 < nb a) by (destruct a; [congruence|unfold nb; cbn [length]; lia]).
  assert (Hc : forall k, cls (c ++ a) (pi s) k = cls c (pi s) k) by (intros k; apply cls_app; lia).
  assert (Hs : sgn (c ++ a) (pi s) = sgn c (pi s)) by (apply sgn_app; lia).
  assert (Hb : bat (c ++ a) (pi s) = bat c (pi s)) by (apply bat_app; lia).
  assert (Hq : (nb (c ++ a) <=? pi s) = false) by (apply Z.leb_gt; lia).
  assert (Hq2 : (nb c <=? pi s) = false) by (apply Z.leb_gt; lia).
  assert (Hq3 : (pi s + 1 <? nb (c ++ a)) = true) by (apply Z.ltb_lt; lia).
  assert (Hm : forall p l, 0 <= p -> 0 <= l -> p + l <= nb c -> Mach.sub (c ++ a) p l = Mach.sub c p l) by (intros; apply msub_app; assumption).
  assert (Hk : forall v, v = vl (sl s) \/ v = pi s - vp (sl s) -> let t z := (v =? 8) && ((49 <? sgn z (vp (sl s) + 5)) || ((sgn z (vp (sl s) + 5) =? 49) && (49 <=? sgn z (vp (sl s) + 7)))) in t (c ++ a) = t c).
  { intros v Hv. cbv zeta. destruct (v =? 8) eqn:E8; [|reflexivity]. apply Z.eqb_eq in E8. rewrite !sgn_app by lia. reflexivity. }
  cbv zeta in Hk.
  destruct L; try discriminate T; cbv [rstep rqline_eol rquri2 eat]; cbv zeta; rewrite ?Hc, ?Hs, ?Hb, ?Hq, ?Hq2; rq_simp; rewrite ?Hq3; rewrite ?Hm by lia; rewrite ?Hk by auto.
  all: intros R; revert R; cases_if; rq_simp; intros R; try discriminate R; injection R as <-; rq_simp; try (left; reflexivity); right; do 2 eexists; (split; [reflexivity|split; [first [left; split; reflexivity|right; split; reflexivity]|rq_simp; lia]]).
Qed.
Lemma hstep_ood sk0 c a L s : a <> [] -> hlab L = true -> HINV sk0 hnum L c s -> fst (hstep c sk0 RULES Int.zero L s) = HOod ->
  exists L' s'', hstep (c ++ a) sk0 RULES Int.zero L s = (L', s'') /\ hbad L' = false /\ L' <> HOod /\
    nl (SH L') = slabel (Z.to_nat (hst (snd (hstep c sk0 RULES Int.zero L s)))) /\ hpi s'' = nb c.
Proof.
  intros Ha HL I. assert (Hs0 : hstop L = false) by (destruct L; try discriminate HL; reflexivity). pose proof (hinv_pos hnum sk0 _ _ _ Hs0 I) as W.
  pose proof (nb_app c a) as Hn. assert (Hp2 : 0 < nb a) by (destruct a; [congruence|unfold nb; cbn [length]; lia]).
  assert (Hc : forall k, cls (c ++ a) (hpi s) k = cls c (hpi s) k) by (intros k; apply cls_app; lia).
  assert (Hs : sgn (c ++ a) (hpi s) = sgn c (hpi s)) by (apply sgn_app; lia).
  assert (Hb : bat (c ++ a) (hpi s) = bat c (hpi s)) by (apply bat_app; lia).
  assert (Hq : (nb (c ++ a) <=? hpi s) = false) by (apply Z.leb_gt; lia).
  assert (Hq2 : (nb c <=? hpi s) = false) by (apply Z.leb_gt; lia).
  assert (Hq3 : (hpi s + 1 <? nb (c ++ a)) = true) by (apply Z.ltb_lt; lia).
  destruct L; try discriminate HL; cbv [hstep hval2 heat hharden]; cbv zeta; rewrite ?Hc, ?Hs, ?Hb, ?Hq, ?Hq2; hs_simp; rewrite ?Hq3;
    cases_if; hs_simp; intros R; try discriminate R; do 2 eexists; (split; [reflexivity|]); repeat split; try reflexivity; try discriminate; hs_simp; cbn [hst] in *; lia.
Qed.
Lemma htail_ood sk0 c a s : a <> [] -> 0 <= hpi s < nb c -> fst (htail sk0 c s) = HOod ->
  fst (htail sk0 (c ++ a) s) = LastLf' /\ slabel (Z.to_nat (hst (snd (htail sk0 c s)))) = SH LastLf' /\ hpi (snd (htail sk0 (c ++ a) s)) = nb c.
Proof.
  intros Ha W. pose proof (nb_app c a) as Hn. assert (Hp2 : 0 < nb a) by (destruct a; [congruence|unfold nb; cbn [length]; lia]).
  unfold htail. cbv zeta. cbn [hpi hset_sol hset_pi]. rewrite sgn_app, cls_app by lia. rewrite (proj2 (Z.ltb_lt (hpi s + 1) (nb (c ++ a)))) by lia.
  cases_if; cbn [fst snd]; intros R; try discriminate R. split; [reflexivity|]. split; [reflexivity|]. cbn [hpi hset_pi]. lia.
Qed.

Lemma mr_snoc x n L s : mrun x hnum RULES n RqBefore S0 = (L, s) -> term L = false -> mrun x hnum RULES (n + 1) RqBefore S0 = rstep x hnum RULES L s.
Proof. intros E T. rewrite (mrun_app g x n 1), E. cbn [fst snd mrun]. rewrite T. destruct (rstep x hnum RULES L s). reflexivity. Qed.

Lemma at_step x M t : 0 < nb x -> At x M t ->
  sterm M = false /\ s_pi t < nb x /\ (fst (sstep x M t) = SEnd \/ NoDone x \/ At x (fst (sstep x M t)) (snd (sstep x M t))).
Proof.
  intros Hx [(n & L & s & EM & T & E & Ep)|(n1 & s1 & n2 & L & s & X & EM & B & N & E1 & E2 & Ep & Es)].
  - destruct (rq_inv x n L s Hx E) as (_ & I). destruct (I T) as (W & _). unfold WF in W.
    assert (HM : sterm M = false) by (destruct M as [L0|L0| | |]; try reflexivity; destruct L; discriminate EM).
    split; [exact HM|]. split; [lia|]. rewrite (sstep_nl x M (SQ L) t ltac:(lia) EM).
    destruct (lbl_eq_dec L RqLineEnd) as [->|NL]; [left; reflexivity|]. right.
    pose proof (mr_snoc x n L s E T) as E'. destruct (sim_rq x L s t T NL Ep) as [(A1 & A2 & A3)|(A1 & A2 & A3)].
    + left. destruct (rstep x hnum RULES L s) as [L' s']. exact (nd_rq x _ L' s' E' A1 A2 A3).
    + right. left. exists (n + 1)%nat, (fst (rstep x hnum RULES L s)), (snd (rstep x hnum RULES L s)). rewrite A1, E'. destruct (rstep x hnum RULES L s). auto.
  - destruct (hd_inv x n1 s1 n2 L s X Hx E1 E2 B) as (I & A). destruct (agree_rd _ _ _ A) as (Nx & Rs & Rc & Rb).
    assert (HM : sterm M = false) by (destruct M as [L0|L0| | |]; try reflexivity; destruct L; discriminate EM).
    assert (Hp : 0 <= hpi s < nb x).
    { destruct (hstop L) eqn:Hs; [|rewrite <- Nx; exact (hinv_pos hnum _ _ _ _ Hs I)]. destruct L; try discriminate Hs; try discriminate B; [|congruence].
      cbn [HINV] in I. destruct I as (I & _). unfold WFH in I. unfold nb in *. lia. }
    split; [exact HM|]. split; [lia|]. rewrite (sstep_nl x M (SH L) t ltac:(lia) EM).
    destruct (hstop L) eqn:Hs.
    + destruct L; try discriminate Hs; try discriminate B; [|congruence]. cbn [sstep]. rewrite Ep.
      destruct (sgn x (hpi s) =? 10) eqn:C; [left; reflexivity|]. right. left. apply (nd_hd x n1 n2 s1 _ s X E1 E2 eq_refl). intros _. rewrite Rs. apply Z.eqb_neq. exact C.
    + right. destruct (hstop_cases _ Hs) as [HL|HC].
      * assert (E3 : hr (sk s1) (n2 + 1) HdrFirst' x (hs_of Z0' Z0' s1) = (fst (hstep X (sk s1) RULES Int.zero L s), snd (hstep X (sk s1) RULES Int.zero L s), X)).
        { rewrite hr_app, E2. cbn [fst snd]. rewrite hrun_S by exact HL. reflexivity. }
        assert (SX : hstep X (sk s1) RULES Int.zero L s = hstep x (sk s1) RULES Int.zero L s) by (apply hstep_agree; [exact HL|lia|exact A]).
        rewrite SX in E3. destruct (sim_hd x (sk s1) L s t HL Ep Es ltac:(lia)) as [Q|[Q|(Q1 & Q2 & Q3)]].
        -- left. eapply (nd_hd x n1 (n2 + 1) s1 _ _ _ E1 E3); destruct (fst (hstep x (sk s1) RULES Int.zero L s)); try discriminate Q; try reflexivity; discriminate.
        -- left. eapply (nd_hd x n1 (n2 + 1) s1 _ _ _ E1 E3); rewrite Q; [reflexivity|discriminate].
        -- destruct (hbad (fst (hstep x (sk s1) RULES Int.zero L s))) eqn:Hb.
           { left. eapply (nd_hd x n1 (n2 + 1) s1 _ _ _ E1 E3); destruct (fst (hstep x (sk s1) RULES Int.zero L s)); try discriminate Hb; try reflexivity; discriminate. }
           destruct (hlbl_eq_dec (fst (hstep x (sk s1) RULES Int.zero L s)) HOod) as [Ho|Ho].
           { left. eapply (nd_hd x n1 (n2 + 1) s1 _ _ _ E1 E3); rewrite Ho; [reflexivity|discriminate]. }
           right. right. do 6 eexists. rewrite Q1. split; [reflexivity|]. split; [exact Hb|]. split; [exact Ho|]. split; [exact E1|]. split; [exact E3|]. auto.
      * subst L. assert (E3 : hr (sk s1) (n2 + 1) HdrFirst' x (hs_of Z0' Z0' s1) = hcmp (sk s1) X s).
        { rewrite hr_app, E2. cbn [fst snd]. rewrite hrun_C. destruct (hcmp (sk s1) X s) as [[? ?] ?]. reflexivity. }
        destruct (hcmp_shape (sk s1) X s I) as [Q|(X' & s0 & P0 & A' & Q & _)].
        -- left. destruct (hcmp (sk s1) X s) as [[L' s'] X']. eapply (nd_hd x n1 (n2 + 1) s1 _ _ _ E1 E3); destruct L'; try discriminate Q; try reflexivity; discriminate.
        -- rewrite Q in E3. assert (A2 : hagree x X' (hpi s0)).
           { rewrite P0. destruct A as (A1 & A2), A' as (B1 & B2). split; [congruence|]. intros i Hi. rewrite B2, A2 by lia. reflexivity. }
           destruct (agree_rd _ _ _ A2) as (Nx' & Rs' & Rc' & _).
           revert E3. unfold htail. cbv zeta. cbn [hpi hset_sol hset_pi]. rewrite Nx', Rs', !Rc', P0. cbn [sstep]. cbv [seat]. cbv zeta. sf. rewrite Ep.
           destruct (negb (cls x (hpi s) 16)); [|destruct (sgn x (hpi s) =? 13); [destruct (hpi s + 1 <? nb x)|]]; cbn [fst snd]; intros E3.
           ++ right. right. do 6 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [exact E1|]. split; [exact E3|]. cbn [hpi hsol hset_sol]. sf. lia.
           ++ right. right. do 6 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [exact E1|]. split; [exact E3|]. cbn [hpi hsol hset_sol hset_pi]. sf. lia.
           ++ left. eapply (nd_hd x n1 (n2 + 1) s1 _ _ _ E1 E3); [reflexivity|discriminate].
           ++ right. right. do 6 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [exact E1|]. split; [exact E3|]. cbn [hpi hsol hset_sol]. sf. lia.
Qed.

Lemma at_run x n : 0 < nb x -> forall M t, At x M t -> fst (srun x n M t) = SEnd \/ NoDone x \/ At x (fst (srun x n M t)) (snd (srun x n M t)).
Proof.
  intros Hx. induction n as [|n IH]; intros M t H; [auto|]. destruct (at_step x M t Hx H) as (T & _ & D). cbn [srun]. rewrite T.
  destruct (sstep x M t) as [M' t']. cbn [fst snd] in D. destruct D as [->|[D|D]]; [rewrite srun_term by reflexivity; auto|auto|exact (IH M' t' D)].
Qed.
Lemma at_live x M t : 0 < nb x -> At x M t -> sterm M = false.
Proof. intros Hx H. exact (proj1 (at_step x M t Hx H)). Qed.

(** *** After a wait, on a longer buffer *)
Lemma mr_ood c a n : a <> [] -> forall L s s', INV c L s -> term L = false -> mrun c hnum RULES n L s = (Ood, s') -> st s' <> 0 ->
  exists n' L' s'', mrun (c ++ a) hnum RULES n' L s = (L', s'') /\
    ((term L' = false /\ nl (SQ L') = slabel (Z.to_nat (st s'))) \/ (L' = HdrFirst /\ slabel (Z.to_nat (st s')) = SH HdrFirst')) /\ pi s'' = nb c.
Proof.
  intros Ha. induction n as [|n IH]; intros L s s' I T E H0; [cbn in E; injection E as -> _; discriminate T|]. cbn [mrun] in E. rewrite T in E.
  destruct (lbl_eq_dec (fst (rstep c hnum RULES L s)) Ood) as [O|O].
  - destruct (rstep c hnum RULES L s) as [L1 s1] eqn:R. cbn [fst] in O. subst L1. rewrite mrun_term in E by reflexivity. injection E as ->.
    destruct (rstep_ood c a L s s' Ha T I R) as [Z|(L' & s'' & R' & Q)]; [contradiction|]. exists 1%nat, L', s''. cbn [mrun]. rewrite T, R'. auto.
  - pose proof (rstep_ext hnum RULES c a L s T I (or_intror O)) as R. pose proof (inv_step c hnum RULES L s T I) as J. cbv zeta in J.
    destruct (rstep c hnum RULES L s) as [L1 s1]. cbn [fst snd] in *. destruct (term L1) eqn:T1; [rewrite mrun_term in E by exact T1; injection E as -> _; congruence|].
    destruct (IH L1 s1 s' (J eq_refl) T1 E H0) as (n' & L' & s'' & R' & Q). exists (S n'), L', s''. cbn [mrun]. rewrite T, R. auto.
Qed.

Lemma hr_ood sk0 a n : a <> [] -> forall L c s s' X, HINV sk0 hnum L c s -> hstop L = false -> hr sk0 n L c s = (HOod, s', X) ->
  exists n' L' s'' X', hr sk0 n' L (c ++ a) s = (L', s'', X') /\ hbad L' = false /\ L' <> HOod /\ nl (SH L') = slabel (Z.to_nat (hst s')) /\ hpi s'' = nb c.
Proof.
  intros Ha. induction n as [|n IH]; intros L c s s' X I T E; [cbn in E; injection E as -> _ _; discriminate T|].
  destruct (hstop_cases _ T) as [HL|HC].
  - rewrite hrun_S in E by exact HL. destruct (hlbl_eq_dec (fst (hstep c sk0 RULES Int.zero L s)) HOod) as [O|O].
    + rewrite O, hrun_stop in E by reflexivity. injection E as E <-. destruct (hstep_ood sk0 c a L s Ha HL I O) as (L' & s'' & R & Q1 & Q2 & Q3 & Q4).
      exists 1%nat, L', s'', (c ++ a). rewrite hrun_S by exact HL. rewrite R. cbn [fst snd hrun]. rewrite <- E. auto.
    + pose proof (hstep_ext sk0 RULES Int.zero hnum c a L s HL I (or_intror O)) as R. pose proof (hinv_step sk0 RULES Int.zero hnum L c s HL I) as J. cbv zeta in J.
      destruct (hstop (fst (hstep c sk0 RULES Int.zero L s))) eqn:T1; [rewrite hrun_stop in E by exact T1; injection E as E _ _; congruence|].
      destruct (IH _ _ _ s' X J T1 E) as (n' & L' & s'' & X' & R' & Q). exists (S n'), L', s'', X'. rewrite hrun_S by exact HL. rewrite R. auto.
  - subst L. rewrite hrun_C in E. destruct (hcmp_shape sk0 c s I) as [B|(X' & s0 & P0 & A' & Q & Qa)].
    + rewrite hrun_stop in E by (destruct (fst (fst (hcmp sk0 c s))); try discriminate B; reflexivity). injection E as E _ _. rewrite E in B. discriminate B.
    + specialize (Qa a I). pose proof (hinv_pos hnum sk0 _ _ _ T I) as Hp. assert (Nx : nb X' = nb c) by (exact (proj1 (agree_rd _ _ _ A'))).
      destruct (hlbl_eq_dec (fst (htail sk0 X' s0)) HOod) as [O|O].
      * rewrite Q in E. cbn [fst snd] in E. rewrite O, hrun_stop in E by reflexivity. injection E as E _.
        exists 1%nat, LastLf', (snd (htail sk0 (X' ++ a) s0)), (X' ++ a). rewrite hrun_C, Qa. cbn [fst snd hrun].
        destruct (htail_ood sk0 X' a s0 Ha ltac:(lia) O) as (R1 & R2 & R3). rewrite R1, <- E, R2, <- Nx. repeat split; try reflexivity; try discriminate; exact R3.
      * pose proof (htail_ext sk0 X' a s0 ltac:(lia) (or_intror O)) as R. pose proof (hinv_cmp sk0 RULES Int.zero hnum cc Hwf Hlen c s I) as J. rewrite Q in E, J. cbn [fst snd] in E, J.
        destruct (hstop (fst (htail sk0 X' s0))) eqn:T1; [rewrite hrun_stop in E by exact T1; injection E as E _ _; congruence|].
        destruct (IH _ _ _ s' X J T1 E) as (n' & L' & s'' & X2 & R' & Q'). exists (S n'), L', s'', X2. rewrite hrun_C, Qa. cbn [fst snd]. rewrite R, <- Nx. auto.
Qed.

Import HapFV.HapState HapFV.HapInc.
Local Notation octs := HapFV.HapOct.octs.
Local Notation isave := (isave int).

(** What is saved holds none of the flags that a parse that starts over
    keeps, except those of the start. *)
Definition Kq0 (fl : int) : Prop := Int.and fl RMASK = FL0.

Lemma set_id : set_fl g FL0 = g.
Proof. unfold set_fl. destruct g as [a b c d e]. cbn [m_fl] in Fl. cbn. rewrite Fl. reflexivity. Qed.
Lemma ok_q0 fl : fl_ok fl -> Kq0 fl -> fl = FL0.
Proof. intros [H _] K. unfold Kq0 in K. unfold RMASK in *. congruence. Qed.

Theorem mach_quiet_ok : QuietOk _ fl_ok (mach_inc g P) Kq0.
Proof.
  constructor; cbn [mach_inc is_first is_call is_parse is_inv sv_keep].
  - exact fl_ok0.
  - vm_compute. reflexivity.
  - intros s b n st fl len l hs b' I K H. destruct (mcall_cases g P s b _ I H) as [(_ & E)|[(k & p & E & _)|[(k & p & E)|(fl0 & n1 & n2 & Hx & F & Fk & E)]]]; try discriminate E.
    destruct (to_in_done _ _ _ _ _ _ _ _ _ _ E) as (E1 & ->).
    assert (fl0 = FL0) as ->. { destruct Fk as [-> | ->]; [exact (ok_q0 _ F K)|exact K]. }
    destruct b as [|a b]; [congruence|]. exists n1, n2. auto.
Qed.

(** *** Between two quiet calls *)
Lemma slabel_nl k : nl (slabel k) = slabel k /\ slabel k <> SEnd /\ slabel k <> SOod.
Proof. do 26 (destruct k as [|k]; [repeat split; discriminate|]). repeat split; discriminate. Qed.

Lemma hinv_sol sk0 L X s : HINV sk0 hnum L X s -> hbad L = false -> L <> HOod -> 0 <= sk0 + hsol s.
Proof.
  intros H B N. destruct L; try discriminate B; try congruence; cbn [HINV] in H; unfold hcom, WFH in H; lia.
Qed.

(** Only the label and the position matter, for a name that begins at 0. *)
Lemma at_weak x M t M' t' : 0 < nb x -> At x M t -> nl M' = nl M -> s_pi t' = s_pi t -> s_sk t' + s_sol t' <= 0 -> At x M' t'.
Proof.
  intros Hx [(n & L & s & EM & T & E & Ep)|(n1 & s1 & n2 & L & s & X & EM & B & N & E1 & E2 & Ep & Es)] HM Hp Hs.
  - left. exists n, L, s. rewrite HM, Hp. auto.
  - right. exists n1, s1, n2, L, s, X. rewrite HM, Hp. repeat (split; [assumption|]). pose proof (hinv_sol _ _ _ _ (proj1 (hd_inv x n1 s1 n2 L s X Hx E1 E2 B)) B N). lia.
Qed.

Definition Sync (s : isave) (h : octs) : Prop :=
  (Z.of_nat (sv_next _ s) = nb (map o2b h) -> h = [] \/ NoDone (map o2b h)) /\
  (sv_st _ s = O \/ forall a, Z.of_nat (sv_next _ s) < nb (map o2b h ++ a) ->
     NoDone (map o2b h ++ a) \/ At (map o2b h ++ a) (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s))).

Lemma fresh_wait x n1 n2 s' b : 0 < nb x -> to_in P (WBUF g x n1 n2) (HW g x n1 n2) = Some (InWait _ s' b) ->
  NoDone x /\ Z.of_nat (sv_next _ s') = nb x /\
  (sv_st _ s' = O \/ forall a, a <> [] -> NoDone (x ++ a) \/ At (x ++ a) (slabel (sv_st _ s')) (sstart (sv_st _ s') (sv_next _ s'))).
Proof.
  intros Hx H. destruct (to_in_wait _ _ _ _ _ H) as (rv & w & p & fl' & cl & bl & l & E & -> & _). clear H.
  split. { intros m1 m2 st0 p0 f0 c0 b0 k0 t0 l0 K. destruct (HW_det g x n1 n2 m1 m2 ltac:(rewrite E; discriminate) ltac:(rewrite K; discriminate)) as (Q & _). rewrite E, K in Q. discriminate Q. }
  assert (Pw : p = nb x). { rewrite <- set_id in E. exact (proj1 (loud_wait g OK FL0 x n1 n2 rv w p fl' cl bl l fl_ok0 Hx E)). }
  cbn [sv_next sv_st]. split; [lia|]. destruct (Nat.eq_dec (Z.to_nat w) 0) as [W0|W0]; [left; exact W0|right]. intros a Ha.
  assert (Hxa : 0 < nb (x ++ a)) by (rewrite nb_app; pose proof (nb_pos a); lia).
  right. unfold HW, WRES in E. destruct (inv0 g x Hx) as [I1 I2]. destruct (mrun x hnum RULES n1 RqBefore S0) as [L1 s1] eqn:E1. destruct L1; try discriminate E.
  - assert (E1' : mrun (x ++ a) hnum RULES n1 RqBefore S0 = (HdrFirst, s1)).
    { rewrite (mrun_ext hnum RULES x a n1 RqBefore S0 I1); [exact E1|right; rewrite E1; discriminate]. }
    pose proof (hsof_inv g x s1 (proj1 (rq_inv x n1 _ _ Hx E1))) as Hh.
    destruct (hr (sk s1) n2 HdrFirst' x (hs_of Z0' Z0' s1)) as [[L2 s2] X2] eqn:E2. destruct L2; try discriminate E.
    + destruct (lstep cc RULES hnum (sl s1) X2 s2) as [L3 s3| |st3 s3 tbl3] eqn:E3; [|discriminate|discriminate].
      destruct (lstep_out _ _ _ _ _ _ _ _ E3) as [-> | ->]; discriminate.
    + injection E as _ <- <- _ _ _ _.
      destruct (hr_ood (sk s1) a n2 Ha _ _ _ _ _ Hh eq_refl E2) as (n' & L' & s'' & X' & R & B & N & EL & Ep).
      right. exists n1, s1, n', L', s'', X'. rewrite (proj1 (slabel_nl _)), EL. repeat (split; [auto; fail|]). cbn [sstart s_pi s_sk s_sol].
      split; [lia|]. pose proof (hinv_sol _ _ _ _ (proj1 (hd_inv (x ++ a) n1 s1 n' L' s'' X' Hxa E1' R B)) B N). lia.
  - destruct (lstep cc RULES hnum (sl s1) x _) as [L3 s3| |st3 s3 tbl3] eqn:E3; [|discriminate|discriminate].
    destruct (lstep_out _ _ _ _ _ _ _ _ E3) as [-> | ->]; discriminate.
  - injection E as _ <- <- _ _ _ _. destruct (mr_ood x a n1 Ha _ _ _ I1 eq_refl E1 ltac:(intros Q; rewrite Q in W0; exact (W0 eq_refl))) as (n' & L' & s'' & R & [(T & EL)|(-> & EL)] & Ep).
    + left. exists n', L', s''. rewrite (proj1 (slabel_nl _)), EL. cbn [sstart s_pi]. repeat (split; [auto; fail|]). lia.
    + right. exists n', s'', O, HdrFirst', (hs_of Z0' Z0' s''), (x ++ a). rewrite EL. repeat (split; [try reflexivity; try discriminate; exact R|]).
      cbn [sstart s_pi s_sk s_sol hs_of hpi hsol]. split; [lia|].
      destruct (hd_inv (x ++ a) n' s'' O HdrFirst' (hs_of Z0' Z0' s'') (x ++ a) Hxa R eq_refl eq_refl) as (Q & _). pose proof (hinv_sol _ _ _ _ Q eq_refl ltac:(discriminate)). cbn [hs_of hsol] in *. lia.
Qed.

Lemma quiet_sync h s : Quiet _ (mach_inc g P) Kq0 h s -> minvar g s h /\ Kq0 (sv_keep _ s) /\ Sync s h.
Proof.
  intros Q. pose proof (inc_account _ _ _ (mach_inc_ok g P OK) _ (quiet_run _ _ _ _ _ Q)) as (I & _). cbn [mach_inc is_inv ip_sv ip_buf] in I.
  pose proof (quiet_keep _ _ _ _ mach_quiet_ok _ _ Q) as K. split; [exact I|]. split; [exact K|]. clear I K.
  induction Q as [b|h s d Q IH|h s s' Q IH Hc K'].
  - split; [|left; reflexivity]. cbn [mach_inc is_first sv_next]. rewrite nb_map. intros H. left. destruct b; [reflexivity|cbn [length] in H; lia].
  - pose proof (inc_account _ _ _ (mach_inc_ok g P OK) _ (quiet_run _ _ _ _ _ Q)) as (I & _). cbn [mach_inc is_inv ip_sv ip_buf] in I. destruct I as (_ & In & _).
    destruct IH as (A & B). split.
    + intros H. rewrite nb_map, length_app in H. assert (d = []) as -> by (destruct d; [reflexivity|cbn [length] in H; lia]). rewrite app_nil_r. apply A. rewrite nb_map. lia.
    + destruct B as [B|B]; [left; exact B|right]. intros a. rewrite map_app, <- app_assoc. apply B.
  - pose proof (inc_account _ _ _ (mach_inc_ok g P OK) _ (quiet_run _ _ _ _ _ Q)) as (I & _). cbn [mach_inc is_inv ip_sv ip_buf] in I.
    pose proof (quiet_keep _ _ _ _ mach_quiet_ok _ _ Q) as K. destruct IH as (A & B). cbn [mach_inc is_call] in Hc.
    assert (FW : h <> [] -> forall fl n1 n2, fl = FL0 -> to_in P (WBUF (set_fl g fl) (map o2b h) n1 n2) (HW (set_fl g fl) (map o2b h) n1 n2) = Some (InWait _ s' h) -> Sync s' h).
    { intros Hne fl n1 n2 -> H. rewrite set_id in H. destruct (fresh_wait _ n1 n2 s' h (ne_nb h Hne) H) as (F1 & F2 & F3). split; [auto|].
      destruct F3 as [F3|F3]; [left; exact F3|right]. intros a Ha. apply F3. intros ->. rewrite app_nil_r in Ha. lia. }
    assert (NE : (sv_next _ s < length h)%nat -> h <> []) by (intros Hn ->; cbn in Hn; lia).
    remember (InWait int s' h) as r eqn:Er. destruct Hc as [Hn|r Hn Hs Hp|n t Hn Hs E|n t Hn Hs E|n t r Hn Hs E Hp].
    + injection Er as <-. split; assumption.
    + subst r. destruct (first_begins g s h I Hn Hs) as (Bg & F). apply (mpass_iff g P _ _ _ _ Bg) in Hp. destruct Hp as (n1 & n2 & Hp).
      exact (FW (NE Hn) _ n1 n2 (ok_q0 _ F K) Hp).
    + injection Er as <-. destruct B as [B|B]; [contradiction|]. pose proof (ne_nb h (NE Hn)) as Hx.
      assert (Hp : 0 <= s_pi (sstart (sv_st _ s) (sv_next _ s)) < nb (map o2b h)) by (cbn [sstart s_pi]; rewrite nb_map; lia).
      pose proof (si_run g (fl2 s) (map o2b h) n _ _ (proj2 Hp) (si_start g s h I Hn Hs)) as R. rewrite E in R. cbn [fst snd si] in R. destruct R as (_ & St & Pe & _).
      split.
      * intros _. right. specialize (B [] ltac:(rewrite app_nil_r; exact (proj2 Hp))). rewrite app_nil_r in B. destruct B as [B|B]; [exact B|].
        destruct (at_run _ n Hx _ _ B) as [D|[D|D]]; [rewrite E in D; discriminate D|exact D|]. rewrite E in D. cbn [fst snd] in D. pose proof (at_live _ _ _ Hx D) as Z. discriminate Z.
      * cbn [sv_st sv_next]. destruct (Z.eq_dec (s_st t) 0) as [Z|Z]; [left; rewrite Z; reflexivity|right]. rewrite Pe. intros a Ha.
        assert (Hne : a <> []) by (intros ->; rewrite app_nil_r in Ha; lia).
        assert (Hxa : 0 < nb (map o2b h ++ a)) by (rewrite nb_app; pose proof (nb_pos a); lia).
        destruct (B a ltac:(rewrite nb_app in *; cbn [sstart s_pi] in Hp; lia)) as [D|D]; [left; exact D|].
        destruct (srun_ext (map o2b h) a n _ _ Hp Hne (at_live _ _ _ Hxa D) t E Z) as (n' & M' & t'' & R & EL & Ep).
        destruct (at_run _ n' Hxa _ _ D) as [D'|[D'|D']]; [rewrite R in D'; cbn [fst] in D'|left; exact D'|rewrite R in D'; cbn [fst snd] in D'].
        -- exfalso. subst M'. exact (proj1 (proj2 (slabel_nl (Z.to_nat (s_st t)))) (eq_sym EL)).
        -- right. apply (at_weak _ M' t''); [exact Hxa|exact D'|rewrite (proj1 (slabel_nl _)); symmetry; exact EL|cbn [sstart s_pi]; lia|cbn; lia].
    + discriminate Er.
    + subst r. apply (mpass_iff g P _ _ _ _ (scan_begins g s h n t I Hn Hs E)) in Hp. destruct Hp as (n1 & n2 & Hp). exact (FW (NE Hn) _ n1 n2 K Hp).
Qed.

Lemma done_to_in X f n st fl len l hs : proj_head P X f = Some (HrDone n st fl len l hs) -> to_in P X f = Some (InDone _ n st fl len l hs (map b2o X)).
Proof.
  destruct f as [? ? ? ? ? ? [|] ?|? ? ? ? ? ? ? ?|]; intros H; [discriminate H|discriminate H| |discriminate H]. unfold to_in. rewrite H. reflexivity.
Qed.

(** IV127: on a run that rewrote nothing, a resumed call finishes whenever
    one call on the octets received would, with the same result
    ([HapInc.quiet_done] is the other direction). *)
Theorem mach_catchup : Catchup _ (mach_inc g P) Kq0.
Proof.
  intros h s n st fl len l hs Q H. destruct (quiet_sync h s Q) as (I & K & A & B).
  destruct H as (b & H). cbn [mach_inc is_parse is_first sv_keep] in H.
  assert (Hne : h <> []) by (intros ->; destruct H; discriminate). pose proof (ne_nb h Hne) as Hx.
  assert (H' : exists n1 n2, to_in P (WBUF g (map o2b h) n1 n2) (HW g (map o2b h) n1 n2) = Some (InDone _ n st fl len l hs b) /\ ~ NoDone (map o2b h)).
  { destruct h as [|a h]; [congruence|]. destruct H as (n1 & n2 & H & ->). rewrite set_id in *. exists n1, n2.
    destruct (HW g (map o2b (a :: h)) n1 n2) as [? ? ? ? ? ? [|] ?|? ? ? ? ? ? ? ?|] eqn:E; try discriminate H.
    split; [apply done_to_in; exact H|]. intros N. exact (N _ _ _ _ _ _ _ _ _ _ E). }
  clear H. destruct H' as (n1 & n2 & H & ND). exists b. cbn [mach_inc is_call].
  assert (Hn : (sv_next _ s < length h)%nat).
  { destruct (Nat.eq_dec (sv_next _ s) (length h)) as [E|E]; [|pose proof (proj1 (proj2 I)); lia]. exfalso. rewrite nb_map in A. destruct (A ltac:(lia)); contradiction. }
  destruct (Nat.eq_dec (sv_st _ s) 0) as [Hs|Hs].
  - destruct (first_begins g s h I Hn Hs) as (Bg & F). apply CFirst; [exact Hn|exact Hs|]. apply (mpass_iff g P _ _ _ _ Bg). rewrite (ok_q0 _ F K), set_id. exists n1, n2. exact H.
  - destruct B as [B|B]; [contradiction|]. specialize (B [] ltac:(rewrite app_nil_r, nb_map; lia)). rewrite app_nil_r in B. destruct B as [B|B]; [contradiction|].
    destruct (srun_total (map o2b h) (S (Z.to_nat (10 * nb (map o2b h) + 10))) (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s))) as (m & Hm).
    { cbn [sstart s_pi]. rewrite nb_map. lia. }
    { cbn [sstart s_pi]. assert (srank (slabel (sv_st _ s)) <= 9) by (generalize (sv_st _ s); intros k; do 26 (destruct k as [|k]; [cbn; lia|]); cbn; lia). lia. }
    destruct (at_run _ m Hx _ _ B) as [D|[D|D]]; [|contradiction|rewrite (at_live _ _ _ Hx D) in Hm; discriminate Hm].
    destruct (srun (map o2b h) m (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s))) as [M t] eqn:E. cbn [fst] in D. subst M.
    apply (CAgain g P s h m t _ Hn Hs E). apply (mpass_iff g P _ _ _ _ (scan_begins g s h m t I Hn Hs E)). unfold fl2. rewrite K, set_id. exists n1, n2. exact H.
Qed.
End CATCH.

(** ** A call gives a result, and only one *)
Section FUN.
Variables (g : mcfg) (P : mpost).
Hypothesis OK : mcfg_ok g.
Import HapFV.HapState HapFV.HapInc.

Lemma mpass_total fl x S : fl_ok fl -> x <> [] -> begins g fl (map o2b x) S -> exists r, mpass g P x S r.
Proof.
  intros F Hx B. destruct (HW_total _ (set_fl_ok g fl OK F) _ (ne_nb x Hx)) as (n1 & n2 & N).
  assert (E : exists r, to_in P (WBUF (set_fl g fl) (map o2b x) n1 n2) (HW (set_fl g fl) (map o2b x) n1 n2) = Some r).
  { destruct (HW (set_fl g fl) (map o2b x) n1 n2) as [? ? ? ? ? ? [|] ?|? ? ? ? ? ? ? ?|]; cbn [to_in proj_head]; [eauto|eauto| |congruence]. destruct (p_head P _ _ _ _); eauto. }
  destruct E as (r & E). exists r. apply (mpass_iff g P _ _ _ _ B). eauto.
Qed.
Lemma mpass_fun fl x S r r' : begins g fl (map o2b x) S -> mpass g P x S r -> mpass g P x S r' -> r = r'.
Proof.
  intros B H H'. apply (mpass_iff g P _ _ _ _ B) in H, H'. destruct H as (n1 & n2 & H), H' as (m1 & m2 & H').
  destruct (HW_det _ _ n1 n2 m1 m2 (to_in_none _ _ _ _ H) (to_in_none _ _ _ _ H')) as (D1 & D2). rewrite D1, D2 in H. congruence.
Qed.

Theorem mcall_total s x : minvar g s x -> exists r, mcall g P s x r.
Proof.
  intros I. destruct (le_lt_dec (length x) (HapInc.sv_next _ s)) as [Hn|Hn]; [exists (InWait _ s x); constructor; exact Hn|].
  assert (Hx : x <> []) by (intros ->; cbn in Hn; lia). destruct (Nat.eq_dec (sv_st _ s) 0) as [Hs|Hs].
  - destruct (first_begins g s x I Hn Hs) as (B & F). destruct (mpass_total _ _ _ F Hx B) as (r & H). exists r. apply CFirst; assumption.
  - destruct (srun_total (map o2b x) (S (Z.to_nat (10 * nb (map o2b x) + 10))) (slabel (sv_st _ s)) (sstart (sv_st _ s) (HapInc.sv_next _ s))) as (m & Hm).
    { cbn [sstart s_pi]. rewrite nb_map. lia. }
    { cbn [sstart s_pi]. assert (srank (slabel (sv_st _ s)) <= 9) by (generalize (sv_st _ s); intros k; do 26 (destruct k as [|k]; [cbn; lia|]); cbn; lia). lia. }
    destruct (srun (map o2b x) m (slabel (sv_st _ s)) (sstart (sv_st _ s) (HapInc.sv_next _ s))) as [M t] eqn:E. cbn [fst] in Hm. destruct M; try discriminate Hm.
    + destruct (mpass_total _ _ _ (minv_fl g s x I) Hx (scan_begins g s x m t I Hn Hs E)) as (r & H). exists r. exact (CAgain g P s x m t r Hn Hs E H).
    + eexists. exact (CScanWait g P s x m t Hn Hs E).
    + eexists. exact (CScanErr g P s x m t Hn Hs E).
Qed.

Theorem mcall_fun s x r r' : minvar g s x -> mcall g P s x r -> mcall g P s x r' -> r = r'.
Proof.
  intros I H H'. assert (D : forall n m M t M' t', srun (map o2b x) n (slabel (sv_st _ s)) (sstart (sv_st _ s) (HapInc.sv_next _ s)) = (M, t) ->
    srun (map o2b x) m (slabel (sv_st _ s)) (sstart (sv_st _ s) (HapInc.sv_next _ s)) = (M', t') -> sterm M = true -> sterm M' = true -> M = M' /\ t = t').
  { intros n m M t M' t' E E' T T'. pose proof (srun_det (map o2b x) n m _ _ ltac:(rewrite E; exact T) ltac:(rewrite E'; exact T')) as Q. rewrite E, E' in Q. injection Q as -> ->. auto. }
  destruct H as [Hn|r Hn Hs Hp|n t Hn Hs E|n t Hn Hs E|n t r Hn Hs E Hp]; destruct H' as [Hn'|r' Hn' Hs' Hp'|m t' Hn' Hs' E'|m t' Hn' Hs' E'|m t' r' Hn' Hs' E' Hp'];
    try lia; try contradiction; try reflexivity; try (destruct (D _ _ _ _ _ _ E E' eq_refl eq_refl) as (Q & Q2); try discriminate Q; subst t').
  - exact (mpass_fun _ _ _ _ _ (proj1 (first_begins g s x I Hn Hs)) Hp Hp').
  - reflexivity.
  - reflexivity.
  - exact (mpass_fun _ _ _ _ _ (scan_begins g s x n t I Hn Hs E) Hp Hp').
Qed.

(** On a quiet run a call that waits is one where one call on the octets
    received so far would not have finished either. *)
Theorem mach_wait_not_done h s s' b' n st fl len l hs : m_fl g = FL0 -> Quiet _ (mach_inc g P) Kq0 h s -> mcall g P s h (InWait _ s' b') ->
  ~ st_head (whole0 _ (mach_inc g P)) h (HrDone n st fl len l hs).
Proof.
  intros Fl Q W. apply (wait_not_done _ _ Kq0 h s s' b' n st fl len l hs (mach_catchup g P OK Fl)); [|exact Q|exact W].
  intros r r' A B. exact (mcall_fun s h r r' (proj1 (quiet_sync g P OK Fl h s Q)) A B).
Qed.
End FUN.

(** ** The counters of [http_hdng_chk] between two calls

    The two calls of a wait and its resumption start from whatever other
    requests left in the counters; [mach_inc] is stated for fixed ones.
    [mcall_cnt] and [minvar_cnt]: with any others the calls and the
    invariant are the same. *)
Section CNT.
Variables (g : mcfg) (P : mpost) (fo fx : int).
Hypothesis OK : mcfg_ok g.
Hypothesis Hc : ccs_cnt (m_cc g).
Local Notation g' := (set_cnt g fo fx).
Local Notation hnum := (m_hnum g).

Definition early (L : lbl) : bool := match L with RqBefore | RqBeforeCr => true | _ => false end.
Lemma late_rq x n : forall L s, early L = false -> early (fst (mrun x hnum RULES n L s)) = false.
Proof.
  induction n as [|n IH]; intros L s H; [exact H|]. cbn [mrun]. destruct (term L); [exact H|].
  assert (E : early (fst (rstep x hnum RULES L s)) = false) by (destruct L; try discriminate H; cbv [rstep rqline_eol rquri2 eat]; cbv zeta; cases_if; reflexivity).
  destruct (rstep x hnum RULES L s). apply IH. exact E.
Qed.
Lemma early_cnt x n : forall L s L' s', early L = true -> mrun x hnum RULES n L s = (L', s') -> early L' = true ->
  mrun x hnum RULES n L (set_hd s fo fx) = (L', set_hd s' fo fx).
Proof.
  induction n as [|n IH]; intros L s L' s' H E H'; [cbn in *; injection E as <- <-; reflexivity|].
  cbn [mrun] in *. assert (T : term L = false) by (destruct L; try discriminate H; reflexivity). rewrite T in *.
  destruct (early (fst (rstep x hnum RULES L s))) eqn:E1.
  - assert (Q : rstep x hnum RULES L (set_hd s fo fx) = (fst (rstep x hnum RULES L s), set_hd (snd (rstep x hnum RULES L s)) fo fx)).
    { destruct L; try discriminate H; revert E1; cbv [rstep eat]; cbv zeta; cbn [pi set_hd]; cases_if; intros E'; try discriminate E'; reflexivity. }
    rewrite Q. destruct (rstep x hnum RULES L s) as [L1 s1]. exact (IH L1 s1 L' s' E1 E H').
  - pose proof (late_rq x n (fst (rstep x hnum RULES L s)) (snd (rstep x hnum RULES L s)) E1) as Q. destruct (rstep x hnum RULES L s) as [L1 s1]. cbn [fst snd] in Q. rewrite E in Q. cbn [fst] in Q. congruence.
Qed.
Lemma lead_cnt fl b p cr : lead g fl b p cr -> lead g' fl b p cr.
Proof.
  intros (Hp & n & H). split; [exact Hp|]. exists n. intros a Ha. cbn [set_cnt m_hnum m_fo m_fx].
  apply (early_cnt (b ++ a) n RqBefore (rq0 fl (m_fo g) (m_fx g)) (leadl cr) _ eq_refl (H a Ha)). destruct cr; reflexivity.
Qed.
Lemma minvar_cnt s b : minvar g s b -> minvar g' s b.
Proof.
  intros (A & B & C & D). split; [exact A|]. split; [exact B|]. split; intros H; [destruct (C H) as (F & L)|destruct (D H) as (F & L)]; (split; [exact F|apply lead_cnt; exact L]).
Qed.

Lemma mpass_cnt fl x S S' r : fl_ok fl -> x <> [] -> begins g fl (map o2b x) S -> begins g' fl (map o2b x) S' -> mpass g P x S r <-> mpass g' P x S' r.
Proof.
  intros F Hx B B'. rewrite (mpass_iff g P _ _ _ _ B), (mpass_iff g' P _ _ _ _ B').
  assert (E : forall n1 n2, HW (set_fl g' fl) (map o2b x) n1 n2 = HW (set_fl g fl) (map o2b x) n1 n2 /\ WBUF (set_fl g' fl) (map o2b x) n1 n2 = WBUF (set_fl g fl) (map o2b x) n1 n2).
  { intros n1 n2. exact (HW_cnt (set_fl g fl) fo fx _ n1 n2 (set_fl_ok g fl OK F) Hc (ne_nb x Hx)). }
  split; intros (n1 & n2 & H); exists n1, n2; destruct (E n1 n2) as (E1 & E2); [rewrite E1, E2|rewrite <- E1, <- E2]; exact H.
Qed.

Theorem mcall_cnt s x r : minvar g s x -> mcall g P s x r <-> mcall g' P s x r.
Proof.
  intros I. pose proof (minvar_cnt s x I) as I'.
  assert (NE : (HapInc.sv_next _ s < length x)%nat -> x <> []) by (intros Hn ->; cbn in Hn; lia).
  split; intros H; destruct H as [Hn|r Hn Hs Hp|n t Hn Hs E|n t Hn Hs E|n t r Hn Hs E Hp].
  - constructor; exact Hn.
  - destruct (first_begins g s x I Hn Hs) as (B & F), (first_begins g' s x I' Hn Hs) as (B' & _). apply CFirst; [exact Hn|exact Hs|]. apply (mpass_cnt _ _ _ _ _ F (NE Hn) B B'). exact Hp.
  - eapply CScanWait; eassumption.
  - eapply CScanErr; eassumption.
  - apply (CAgain g' P s x n t r Hn Hs E). apply (mpass_cnt _ _ _ _ _ (minv_fl g s x I) (NE Hn) (scan_begins g s x n t I Hn Hs E) (scan_begins g' s x n t I' Hn Hs E)). exact Hp.
  - constructor; exact Hn.
  - destruct (first_begins g s x I Hn Hs) as (B & F), (first_begins g' s x I' Hn Hs) as (B' & _). apply CFirst; [exact Hn|exact Hs|]. apply (mpass_cnt _ _ _ _ _ F (NE Hn) B B'). exact Hp.
  - eapply CScanWait; eassumption.
  - eapply CScanErr; eassumption.
  - apply (CAgain g P s x n t r Hn Hs E). apply (mpass_cnt _ _ _ _ _ (minv_fl g s x I) (NE Hn) (scan_begins g s x n t I Hn Hs E) (scan_begins g' s x n t I' Hn Hs E)). exact Hp.
Qed.
End CNT.
