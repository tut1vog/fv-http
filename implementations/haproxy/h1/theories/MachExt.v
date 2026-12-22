(** * IV102, IV106: what the label machine reads

    Pure facts about the machine of [Mach], [MachH], [MachC] and [MachL]:
    a transition on a buffer [c ++ a] is the transition on [c], as long as
    it stays inside [c].  With this a run that ends inside [c] does not
    depend on what follows ([MachStage]).

    The parsers of field values are parameters of the machine ([ccs]).
    What is used of them is [ccs_wf] ([HdRunM]: the value they keep is
    inside the old one) and [ccs_len]: the two that rewrite the value in
    place write as many octets as it had.  The C contracts [conn_ok] and
    [upg_ok] say the second again; they are not proved (H8k1). *)
From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Lib Ist Callee Mach RqBase RqRun MachH MachC HdBase HdCBase HdC UriM UriFn2 MachL HdRunM.
Import ListNotations.
Local Open Scope Z_scope.

Definition ccs_len (cc : ccs) : Prop :=
  (forall v fl, let '(_, _, ys) := conn_c cc v fl in length ys = length v) /\
  (forall v fl r fo fx, let '(_, _, ys, _, _) := upg_c cc v fl r fo fx in length ys = length v).

(** ** Reading a prefix *)
Lemma nb_app c a : nb (c ++ a) = nb c + nb a.
Proof. unfold nb. rewrite length_app. lia. Qed.
Lemma nb_pos c : 0 <= nb c.
Proof. unfold nb. lia. Qed.
Lemma nth_pre (c a : list byte) i d : 0 <= i < nb c -> nth (Z.to_nat i) (c ++ a) d = nth (Z.to_nat i) c d.
Proof. unfold nb. intros H. apply app_nth1. lia. Qed.
Lemma bat_app c a i : 0 <= i < nb c -> bat (c ++ a) i = bat c i.
Proof. apply nth_pre. Qed.
Lemma sgn_app c a i : 0 <= i < nb c -> sgn (c ++ a) i = sgn c i.
Proof. intros H. unfold sgn. rewrite bat_app by exact H. reflexivity. Qed.
Lemma cls_app c a i k : 0 <= i < nb c -> cls (c ++ a) i k = cls c i k.
Proof. intros H. unfold cls. rewrite bat_app by exact H. reflexivity. Qed.
Lemma msub_app c a p l : 0 <= p -> 0 <= l -> p + l <= nb c -> Mach.sub (c ++ a) p l = Mach.sub c p l.
Proof.
  unfold Mach.sub, nb. intros H1 H2 H3. rewrite skipn_app, firstn_app.
  replace (Z.to_nat l - length (skipn (Z.to_nat p) c))%nat with 0%nat by (rewrite length_skipn; lia).
  rewrite firstn_O. apply app_nil_r.
Qed.
Lemma csub_app c a p l : 0 <= p -> 0 <= l -> p + l <= nb c -> MachC.sub (c ++ a) p l = MachC.sub c p l.
Proof. exact (msub_app c a p l). Qed.
Lemma usub_app c a p l : 0 <= p -> 0 <= l -> p + l <= nb c -> usub (c ++ a) p l = usub c p l.
Proof. exact (msub_app c a p l). Qed.
Lemma ub_app c a i : 0 <= i < nb c -> ub (c ++ a) i = ub c i.
Proof. intros H. unfold ub. rewrite nth_pre by exact H. reflexivity. Qed.

Ltac cases_if :=
  repeat match goal with
  | |- context [harden ?a ?b ?c ?d] => let fo := fresh "fo" in let fx := fresh "fx" in let r := fresh "r" in
      destruct (harden a b c d) as [[fo fx] r]
  | |- context [if ?c then _ else _] =>
      lazymatch c with context [if _ then _ else _] => fail | _ =>
      let E := fresh "E" in destruct c eqn:E; [try apply Z.ltb_lt in E; try apply Z.leb_le in E; try apply Z.eqb_eq in E
                                              | try apply Z.ltb_ge in E; try apply Z.leb_gt in E; try apply Z.eqb_neq in E] end
  end.

Ltac rq_simp := cbn [fst snd pi sk sl sol flags hc vp vl up ul mp ml sl_m sl_u sl_v sl_meth set_pi set_st set_sol set_flags set_hd set_sl] in *.
Ltac hs_simp := cbn [fst snd hpi hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd] in *.
Ltac fin_ext := let K := fresh "K" in intros [K|K]; first [reflexivity | exfalso; lia | exfalso; congruence].

(** ** The request line *)
Section RQ.
Variables (hnum rules : int).

Lemma rstep_ext c a L s : term L = false -> INV c L s ->
  pi (snd (rstep (c ++ a) hnum rules L s)) < nb c \/ fst (rstep c hnum rules L s) <> Ood ->
  rstep (c ++ a) hnum rules L s = rstep c hnum rules L s.
Proof.
  intros HL [Hw HI]. unfold WF in Hw. pose proof (nb_app c a) as Hn. pose proof (nb_pos a) as Ha.
  assert (Hc : forall k, cls (c ++ a) (pi s) k = cls c (pi s) k) by (intros k; apply cls_app; lia).
  assert (Hs : sgn (c ++ a) (pi s) = sgn c (pi s)) by (apply sgn_app; lia).
  assert (Hb : bat (c ++ a) (pi s) = bat c (pi s)) by (apply bat_app; lia).
  assert (Hq : (nb (c ++ a) <=? pi s) = (nb c <=? pi s)) by (destruct (Z.leb_spec (nb (c ++ a)) (pi s)), (Z.leb_spec (nb c) (pi s)); lia || reflexivity).
  assert (Hv : forall l p, vp l = p -> 0 <= p -> p + 8 <= pi s ->
     sgn (c ++ a) (p + 5) = sgn c (p + 5) /\ sgn (c ++ a) (p + 7) = sgn c (p + 7)) by (intros; split; apply sgn_app; lia).
  assert (Heol : forall s0, pi s0 = pi s -> 0 <= vp (sl s0) -> vp (sl s0) + vl (sl s0) <= pi s ->
     pi (snd (rqline_eol (c ++ a) hnum s0)) < nb c \/ fst (rqline_eol c hnum s0) <> Ood ->
     rqline_eol (c ++ a) hnum s0 = rqline_eol c hnum s0).
  { intros s0 E0 V1 V2. unfold rqline_eol. rewrite E0, Hs.
    destruct (vl (sl s0) =? 8) eqn:E8; cbn [andb].
    - apply Z.eqb_eq in E8. destruct (Hv _ _ eq_refl V1 ltac:(lia)) as (-> & ->).
      cbv zeta. unfold eat. cases_if; rq_simp; rewrite ?E0 in *; fin_ext.
    - cbv zeta. unfold eat. cases_if; rq_simp; rewrite ?E0 in *; fin_ext. }
  destruct L; try discriminate HL; cbv [rstep]; cbv zeta.
  all: try (apply Heol; cbn [set_sl sl_v sl_u pi sl vp vl]; lia).
  all: try reflexivity.
  all: rewrite ?Hc, ?Hs, ?Hb, ?Hq.
  all: try (rewrite !msub_app by lia).
  all: try (match goal with |- context [rqline_eol] =>
         destruct (cls c (pi s) 64); [|destruct (cls c (pi s) 16);
           [apply Heol; cbn [set_sl sl_v pi sl vp vl]; lia|reflexivity]] end).
  all: unfold rquri2, eat; rewrite ?Hc, ?Hs, ?Hb; cases_if;
    rq_simp; fin_ext.
Qed.

Lemma rstep_mono x L s : pi s <= pi (snd (rstep x hnum rules L s)).
Proof.
  destruct L; cbv [rstep rqline_eol rquri2 eat]; cbv zeta; cases_if;
    rq_simp; lia.
Qed.

Lemma mrun_term x n L s : term L = true -> mrun x hnum rules n L s = (L, s).
Proof. intros H. destruct n; cbn [mrun]; [|rewrite H]; reflexivity. Qed.

Lemma mrun_mono x n L s : pi s <= pi (snd (mrun x hnum rules n L s)).
Proof.
  revert L s. induction n as [|n IH]; intros L s; cbn [mrun]; [cbn; lia|]. destruct (term L); [cbn; lia|].
  pose proof (rstep_mono x L s) as H. destruct (rstep x hnum rules L s) as [L' s']. cbn [snd] in H. specialize (IH L' s'). lia.
Qed.

Lemma mrun_ext c a n L s : INV c L s ->
  pi (snd (mrun (c ++ a) hnum rules n L s)) < nb c \/ fst (mrun c hnum rules n L s) <> Ood ->
  mrun (c ++ a) hnum rules n L s = mrun c hnum rules n L s.
Proof.
  revert L s. induction n as [|n IH]; intros L s HI K; cbn [mrun] in *; [reflexivity|].
  destruct (term L) eqn:HT; [reflexivity|].
  assert (E : rstep (c ++ a) hnum rules L s = rstep c hnum rules L s).
  { apply rstep_ext; [exact HT|exact HI|]. destruct K as [K|K].
    - left. destruct (rstep (c ++ a) hnum rules L s) as [L' s'] eqn:E. pose proof (mrun_mono (c ++ a) n L' s'). cbn [snd] in *. lia.
    - right. destruct (rstep c hnum rules L s) as [L' s'] eqn:E. cbn [fst] in *. intros ->. apply K. rewrite mrun_term by reflexivity. reflexivity. }
  rewrite E in K |- *. pose proof (inv_step c hnum rules L s HT HI) as HI'. cbv zeta in HI'.
  destruct (rstep c hnum rules L s) as [L' s'] eqn:E'. cbn [fst snd] in HI'.
  destruct (term L') eqn:HT'; [rewrite !mrun_term by exact HT'; reflexivity|]. apply IH; [apply HI'; reflexivity|exact K].
Qed.

(** More transitions change nothing once the run has ended. *)
Lemma mrun_more x n k L s : term (fst (mrun x hnum rules n L s)) = true ->
  mrun x hnum rules (n + k) L s = mrun x hnum rules n L s.
Proof.
  revert L s. induction n as [|n IH]; intros L s H; cbn [mrun plus] in *; [apply mrun_term; exact H|].
  destruct (term L); [reflexivity|]. destruct (rstep x hnum rules L s). apply IH. exact H.
Qed.
End RQ.

(** ** The header section *)
Section HD.
Variables (sk : Z) (rules h1st hnum : int) (cc : ccs).
Hypothesis Hwf : ccs_wf cc.
Hypothesis Hlen : ccs_len cc.

Local Notation HI := (HINV sk hnum).
Local Notation hst1 x := (hstep x sk rules h1st).
Local Notation hcmp := (hcomplete cc sk rules h1st hnum).

Lemma hstep_ext c a L s : hlab L = true -> HI L c s ->
  hpi (snd (hst1 (c ++ a) L s)) < nb c \/ fst (hst1 c L s) <> HOod ->
  hst1 (c ++ a) L s = hst1 c L s.
Proof.
  intros HL H. pose proof (nb_app c a) as Hn. pose proof (nb_pos a) as Ha.
  assert (Hp : 0 <= hpi s < nb c).
  { destruct L; try discriminate HL; cbn [HINV] in H;
      repeat match type of H with hcom _ _ _ _ => fail 1 | _ /\ _ => destruct H as [H _] end; destruct H as [H _]; unfold WFH in H; lia. }
  assert (Hc : forall k, cls (c ++ a) (hpi s) k = cls c (hpi s) k) by (intros k; apply cls_app; lia).
  assert (Hs : sgn (c ++ a) (hpi s) = sgn c (hpi s)) by (apply sgn_app; lia).
  assert (Hb : bat (c ++ a) (hpi s) = bat c (hpi s)) by (apply bat_app; lia).
  assert (Hq : (nb (c ++ a) <=? hpi s) = (nb c <=? hpi s)) by (destruct (Z.leb_spec (nb (c ++ a)) (hpi s)), (Z.leb_spec (nb c) (hpi s)); lia || reflexivity).
  destruct L; try discriminate HL; cbv [hstep hval2 heat hharden]; cbv zeta; rewrite ?Hc, ?Hs, ?Hb, ?Hq; cases_if;
    hs_simp; fin_ext.
Qed.

Lemma hstep_mono x L s : hpi s <= hpi (snd (hst1 x L s)).
Proof.
  destruct L; cbv [hstep hval2 heat hharden]; cbv zeta; cases_if;
    hs_simp; lia.
Qed.

Lemma trim1_app c a f i e : 0 <= sk + i -> sk + e <= nb c -> trim1 sk (c ++ a) f i e = trim1 sk c f i e.
Proof.
  revert i. induction f as [|f IH]; intros i H1 H2; cbn [trim1]; [reflexivity|].
  destruct (i <? e) eqn:E; cbn [andb]; [|reflexivity]. apply Z.ltb_lt in E. rewrite cls_app by lia.
  destruct (cls c (sk + i) 4); [apply IH; lia|reflexivity].
Qed.
Lemma trim2_app c a f e i : 0 <= sk + i -> sk + e <= nb c -> trim2 sk (c ++ a) f e i = trim2 sk c f e i.
Proof.
  revert e. induction f as [|f IH]; intros e H1 H2; cbn [trim2]; [reflexivity|].
  destruct (i <? e - 1) eqn:E; cbn [andb]; [|reflexivity]. apply Z.ltb_lt in E. rewrite cls_app by lia.
  destruct (cls c (sk + e - 1) 4); [apply IH; lia|reflexivity].
Qed.

Lemma rplc_app c a p ys : 0 <= p -> p + Z.of_nat (length ys) <= nb c -> rplc (c ++ a) p ys = rplc c p ys ++ a.
Proof.
  unfold rplc, nb. intros H1 H2. rewrite firstn_app, skipn_app.
  replace (Z.to_nat p - length c)%nat with 0%nat by lia.
  replace (Z.to_nat p + length ys - length c)%nat with 0%nat by lia.
  rewrite firstn_O, app_nil_r. cbn [skipn]. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma rplc_len c p ys : 0 <= p -> p + Z.of_nat (length ys) <= nb c -> length (rplc c p ys) = length c.
Proof. unfold rplc, nb. intros H1 H2. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Definition dapp (a : list byte) (r : dres) : dres :=
  match r with DSkip s x => DSkip s (x ++ a) | DAdd s x v => DAdd s (x ++ a) v | DOut L s x => DOut L s (x ++ a) end.
Definition dbuf (r : dres) : list byte := match r with DSkip _ x | DAdd _ x _ | DOut _ _ x => x end.

(** The values the table holds are inside the buffer. *)
Definition hvals (c : list byte) (s : hs) : Prop :=
  forall i np nl hp hln, nth_error (hl s) i = Some (np, nl, hp, hln) -> vok c hp hln.

Lemma hval_nth c s i np nl hp hln : hvals c s -> nth i (hl s) (0, 0, 0, 0) = (np, nl, hp, hln) -> vok c hp hln.
Proof.
  intros H E. destruct (nth_error (hl s) i) as [e|] eqn:N.
  - assert (Ee : e = (np, nl, hp, hln)) by (rewrite <- E; symmetry; apply nth_error_nth; exact N). subst e. exact (H _ _ _ _ _ N).
  - apply nth_error_None in N. pose proof (nth_overflow (hl s) (0, 0, 0, 0) N) as Q. assert (Ee : (0, 0, 0, 0) = (np, nl, hp, hln)) by (rewrite <- E; symmetry; exact Q). injection Ee as <- <- <- <-. unfold vok. lia.
Qed.

Lemma hchain_ext c a s np nl vp vl :
  0 <= np -> 0 <= nl -> np + nl <= nb c -> 0 <= vp -> 0 <= vl -> vp + vl <= nb c -> hvals c s ->
  hchain cc rules h1st (c ++ a) s np nl vp vl = dapp a (hchain cc rules h1st c s np nl vp vl) /\
  length (dbuf (hchain cc rules h1st c s np nl vp vl)) = length c.
Proof.
  intros N1 N2 N3 V1 V2 V3 HV. unfold hchain. cbv zeta. rewrite !(csub_app c a) by assumption.
  assert (Lv : Z.of_nat (length (MachC.sub c vp vl)) = vl) by (apply sub_len; unfold nb in *; lia).
  destruct (negb _ && _); [split; reflexivity|]. destruct (_ && _); [split; reflexivity|].
  destruct (ieqb (MachC.sub c np nl) s_te).
  { destruct (Int.lt _ _); [split; reflexivity|]. destruct (Int.eq _ _); split; reflexivity. }
  destruct (ieqb (MachC.sub c np nl) s_cl).
  { destruct (cl_c cc _ _ _ _ _ _) as [[[[[r bl] off] len] fo] fx]. destruct (Int.lt _ _); [split; reflexivity|]. destruct (Int.eq _ _); split; reflexivity. }
  destruct (ieqb (MachC.sub c np nl) s_conn).
  { pose proof (proj1 Hlen (MachC.sub c vp vl) (hflags s)) as Hy. destruct (conn_c cc _ _) as [[fl len] ys].
    rewrite rplc_app by lia. destruct (Int64.eq _ _); (split; [reflexivity|]); cbn [dbuf]; apply rplc_len; lia. }
  destruct (ieqb (MachC.sub c np nl) s_upg).
  { pose proof (proj2 Hlen (MachC.sub c vp vl) (hflags s) rules (hfound s) (hfixed s)) as Hy. destruct (upg_c cc _ _ _ _ _) as [[[[fl len] ys] fo] fx].
    rewrite rplc_app by lia. destruct (Int64.eq _ _); (split; [reflexivity|]); cbn [dbuf]; apply rplc_len; lia. }
  destruct (negb _ && _); [|split; reflexivity].
  destruct (hidx s =? -1); [destruct (auth_c cc _); split; reflexivity|].
  destruct (nth (Z.to_nat (hidx s)) (hl s) (0, 0, 0, 0)) as [[[np' nl'] hp] hln] eqn:En.
  destruct (hval_nth _ _ _ _ _ _ _ HV En) as (P1 & P2 & P3). rewrite (csub_app c a hp hln) by (unfold nb; lia).
  destruct (negb _); [split; reflexivity|]. destruct (hharden rules s 1) as [s0 r]. destruct r; split; reflexivity.
Qed.

Lemma hbody_ext c a s np nl vp vl :
  0 <= np -> 0 <= nl -> np + nl <= nb c -> 0 <= vp -> 0 <= vl -> vp + vl <= nb c -> hvals c s ->
  hbody cc rules h1st (c ++ a) s np nl vp vl = dapp a (hbody cc rules h1st c s np nl vp vl) /\
  length (dbuf (hbody cc rules h1st c s np nl vp vl)) = length c.
Proof.
  intros N1 N2 N3 V1 V2 V3 HV. unfold hbody. cbv zeta. rewrite !(csub_app c a np nl) by assumption.
  match goal with |- context [let '(_, _) := ?b in _] => assert (Es : hl (fst b) = hl s) end.
  { unfold hharden. cases_if; reflexivity. }
  match goal with |- context [let '(_, _) := ?b in _] => destruct b as [s0 us] end. cbn [fst] in Es.
  destruct us; [split; reflexivity|]. apply hchain_ext; try assumption. unfold hvals. rewrite Es. exact HV.
Qed.

Lemma htail_ext c a s : 0 <= hpi s < nb c -> hpi (snd (htail sk (c ++ a) s)) < nb c \/ fst (htail sk c s) <> HOod ->
  htail sk (c ++ a) s = htail sk c s.
Proof.
  intros Hp. pose proof (nb_app c a) as Hn. pose proof (nb_pos a) as Ha. unfold htail. cbv zeta. cbn [hpi hset_sol].
  rewrite sgn_app, cls_app by lia. cases_if; hs_simp; fin_ext.
Qed.

Lemma htail_mono x s : hpi s <= hpi (snd (htail sk x s)).
Proof. unfold htail. cbv zeta. cases_if; hs_simp; lia. Qed.

Lemma HINV_ge0 c s : HI Complete c s -> 0 <= sk.
Proof. intros ((H & _) & _). unfold WFH in H. lia. Qed.

(** The end of a header line. *)
Lemma hcomplete_ext c a s : HI Complete c s ->
  (hpi (snd (fst (hcmp (c ++ a) s))) < nb c /\ fst (fst (hcmp (c ++ a) s)) <> HInvalid) \/ fst (fst (hcmp c s)) <> HOod ->
  hcmp (c ++ a) s = (fst (hcmp c s), snd (hcmp c s) ++ a).
Proof.
  intros (HC & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5). pose proof HC as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4).
  unfold hcomplete. cbv zeta.
  pose proof (trim1_range sk c (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia)) as Hsov.
  rewrite (trim1_app c a) by lia. set (sov := trim1 sk c _ (hsov s) (heol s)) in *.
  pose proof (trim2_range sk c (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia)) as Heol.
  rewrite (trim2_app c a) by lia. set (eol := trim2 sk c _ (heol s) sov) in *.
  cbn [hhc hsol hcol hset_sov hset_eol].
  destruct (Int.unsigned hnum <=? hhc s) eqn:Ef; [intros _; reflexivity|].
  set (s0 := hset_sov (hset_eol s eol) sov).
  destruct (hbody_ext c a s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov)) as (-> & Lb); try lia; [exact C4|].
  pose proof (hbody_dinv rules h1st cc Hwf c s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov) ltac:(lia) ltac:(lia)
                ltac:(unfold nb in *; lia)) as HD.
  destruct (hbody cc rules h1st c s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov)) as [s' X' | s' X' [vp vl] | L s' X'];
    cbn [dapp dbuf dinv] in *.
  - destruct HD as (D1 & _). cbn [hpi s0 hset_sov hset_eol] in D1.
    assert (Nb : nb X' = nb c) by (unfold nb; lia).
    intros K. rewrite (htail_ext X' a s'); [destruct (htail sk X' s'); reflexivity|rewrite Nb, D1; lia|].
    destruct (htail sk (X' ++ a) s') as [L1 s1], (htail sk X' s') as [L2 s2]. cbn [fst snd] in *. rewrite Nb. destruct K as [[K _]|K]; auto.
  - destruct HD as (D1 & _). cbn [hpi s0 hset_sov hset_eol] in D1.
    assert (Nb : nb X' = nb c) by (unfold nb; lia). set (s3 := hadd s' _).
    assert (D3 : hpi s3 = hpi s) by exact D1.
    intros K. rewrite (htail_ext X' a s3); [destruct (htail sk X' s3); reflexivity|rewrite Nb, D3; lia|].
    destruct (htail sk (X' ++ a) s3) as [L1 s1], (htail sk X' s3) as [L2 s2]. cbn [fst snd] in *. rewrite Nb. destruct K as [[K _]|K]; auto.
  - intros _. reflexivity.
Qed.

(** The buffer keeps its length. *)
Lemma hcomplete_len c s : HI Complete c s -> length (snd (hcmp c s)) = length c.
Proof.
  intros (HC & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5). pose proof HC as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4).
  unfold hcomplete. cbv zeta.
  pose proof (trim1_range sk c (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia)) as Hsov.
  set (sov := trim1 sk c _ (hsov s) (heol s)) in *.
  pose proof (trim2_range sk c (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia)) as Heol.
  set (eol := trim2 sk c _ (heol s) sov) in *.
  cbn [hhc hsol hcol hset_sov hset_eol]. destruct (Int.unsigned hnum <=? hhc s); [reflexivity|].
  destruct (hbody_ext c [] (hset_sov (hset_eol s eol) sov) (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov)) as (_ & Lb); try lia; [exact C4|].
  destruct (hbody _ _ _ _ _ _ _ _ _) as [s' X' | s' X' [vp vl] | L s' X']; cbn [dbuf] in Lb.
  - destruct (htail sk X' s'). exact Lb.
  - match goal with |- context [htail sk X' ?s3] => destruct (htail sk X' s3) end. exact Lb.
  - exact Lb.
Qed.

Lemma hinv_cmp c s : HI Complete c s -> HI (fst (fst (hcmp c s))) (snd (hcmp c s)) (snd (fst (hcmp c s))).
Proof. intros H. apply (hinv_complete sk rules h1st hnum cc Hwf c s H). apply hcomplete_len. exact H. Qed.

Lemma hcomplete_mono c s : HI Complete c s -> fst (fst (hcmp c s)) = HInvalid \/ fst (fst (hcmp c s)) = HUnsup \/ hpi s <= hpi (snd (fst (hcmp c s))).
Proof.
  intros (HC & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5). pose proof HC as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4).
  unfold hcomplete. cbv zeta.
  pose proof (trim1_range sk c (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia)) as Hsov.
  set (sov := trim1 sk c _ (hsov s) (heol s)) in *.
  pose proof (trim2_range sk c (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia)) as Heol.
  set (eol := trim2 sk c _ (heol s) sov) in *.
  cbn [hhc hsol hcol hset_sov hset_eol]. destruct (Int.unsigned hnum <=? hhc s); [right; right; cbn; lia|].
  set (s0 := hset_sov (hset_eol s eol) sov).
  pose proof (hbody_dinv rules h1st cc Hwf c s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov) ltac:(lia) ltac:(lia)
                ltac:(unfold nb in *; lia)) as HD.
  destruct (hbody cc rules h1st c s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov)) as [s' X' | s' X' [vp vl] | L s' X'];
    cbn [dinv] in HD.
  - right. right. destruct HD as (D1 & _). change (hpi s0) with (hpi s) in D1. pose proof (htail_mono X' s') as M.
    destruct (htail sk X' s'). cbn [fst snd] in *. lia.
  - right. right. destruct HD as (D1 & _). change (hpi s0) with (hpi s) in D1.
    match goal with |- context [htail sk X' ?s3] => pose proof (htail_mono X' s3) as M; destruct (htail sk X' s3) end. cbn [fst snd hadd hpi] in *. lia.
  - destruct HD as ([-> | ->] & _); [left; reflexivity|right; left; reflexivity].
Qed.
End HD.
