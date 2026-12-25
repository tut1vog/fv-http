(** * A finished head section reads as the reference says

    The label machine for [h1_headers_to_hdr_list] ([mach_stages], which
    the Clight proofs tie to the C code) against the reference
    ([HeadSpec.HeadIs]) that HF and the lifecycle theorems use.  What is asked:
    - [CcRead]: the parsers of field values (Transfer-Encoding,
      Content-Length, Connection, Upgrade, Host) agree with the reference
      when they accept (H8k1);
    - [PostRead]: the checks after the parser accept only what the
      reference accepts (H8f).
    Two restrictions: the section is at most [Int.max_signed] octets, and
    the method is not CONNECT (there HAProxy may shorten the Host value;
    [HeadCon] shows that the statement without it is false). *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders HapReq.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Glob Callee Mach RqRun MachH MachC HdRunM HdRun UriM MachL H1Run H1Main MachExt MachRun MachSim MachStage.
From HapFV Require Import HapOct HapState.
From FvHapBridge Require Import HeadSpec.
From FvH1B Require Import HeadBase HeadRq HeadHd HeadUri HeadLast.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ** The version bit stays through the header lines *)
Section V11.
Variables (hnum : int) (cc : ccs) (sk : Z).
Hypothesis RD : CcRead cc.
Local Notation v16 s := (iand (hflags s) 16).
Lemma hchain_v16 x s np nl vp vl : v16 (dst (hchain cc RULES Int.zero x s np nl vp vl)) = v16 s.
Proof.
  unfold hchain. cbv zeta. destruct (negb _ && _); [reflexivity|]. destruct (_ && _); [reflexivity|].
  set (v := MachC.sub x vp vl). destruct (rd_v11 _ RD v (hflags s)) as (K1 & K2 & K3).
  destruct (ieqb _ MachC.s_te); [destruct (Int.lt _ _); [exact K1|]; destruct (Int.eq _ _); exact K1|].
  destruct (ieqb _ MachC.s_cl).
  { destruct (cl_c cc _ _ _ _ _ _) as [[[[[r bl] off] len] fo] fx]. destruct (Int.lt _ _); [reflexivity|]. destruct (Int.eq _ _); [reflexivity|].
    cbn [dst hflags hset_len hset_fl hset_hd]. change Int.one with (Int.repr 1). apply iand_or_ne. reflexivity. }
  destruct (ieqb _ MachC.s_conn); [destruct (conn_c cc v (hflags s)) as [[f' len] ys]; destruct (Int64.eq _ _); exact K2|].
  destruct (ieqb _ MachC.s_upg); [specialize (K3 (hfound s) (hfixed s)); destruct (upg_c cc v (hflags s) _ _ _) as [[[[f' len] ys] fo] fx]; destruct (Int64.eq _ _); exact K3|].
  destruct (_ && _); [|reflexivity]. destruct (hidx s =? -1); [destruct (auth_c _ _); reflexivity|]. destruct (nth _ _ _) as [[[? ?] ?] ?]. destruct (negb _); [reflexivity|].
  unfold hharden. destruct (harden _ _ _ _) as [[? ?] ?]. destruct (negb _); reflexivity.
Qed.
Lemma hbody_v16 x s np nl vp vl : v16 (dst (hbody cc RULES Int.zero x s np nl vp vl)) = v16 s.
Proof.
  unfold hbody. cbv zeta. unfold hharden.
  destruct (iand (hfound s) 4); [destruct (negb (Int.eq Int.zero _)); destruct (has_us_b _)|]; repeat (destruct (harden _ _ _ _) as [[? ?] ?]); cbv iota beta; try destruct (negb _); try reflexivity; rewrite ?hchain_v16; reflexivity.
Qed.
Lemma htail_v16 x s : v16 (snd (htail sk x s)) = v16 s.
Proof. unfold htail. cbv zeta. destruct (negb _); [reflexivity|]. destruct (_ =? 13); [|reflexivity]. destruct (_ <? _); reflexivity. Qed.
Lemma hcomplete_v16 x s : let '(_, s', _) := hcomplete cc sk RULES Int.zero hnum x s in v16 s' = v16 s.
Proof.
  unfold hcomplete. cbv zeta. destruct (_ <=? _); [reflexivity|]. set (s1 := hset_sov _ _).
  match goal with |- context [hbody cc RULES Int.zero x s1 ?a ?b ?c ?d] => pose proof (hbody_v16 x s1 a b c d) as K; destruct (hbody cc RULES Int.zero x s1 a b c d) as [s' x'|s' x' [vp vl]|L s' x'] end; cbn [dst] in K.
  - pose proof (htail_v16 x' s') as T. destruct (htail sk x' s') as [L s'']. cbn [snd] in T. rewrite T. exact K.
  - match goal with |- context [htail sk x' ?z] => pose proof (htail_v16 x' z) as T; destruct (htail sk x' z) as [L s''] end. cbn [snd] in T. rewrite T. exact K.
  - exact K.
Qed.
Lemma hstep_v16 L x s : v16 (snd (MachH.hstep x sk RULES Int.zero L s)) = v16 s.
Proof.
  destruct L; cbv [MachH.hstep hval2 heat hharden]; cbv zeta; MachExt.cases_if; reflexivity.
Qed.
Lemma hrun_v16 n : forall L x s, let '(_, s', _) := HdRun.hrun hnum Int.zero RULES sk cc n L x s in v16 s' = v16 s.
Proof.
  induction n as [|n IH]; intros L x s; cbn [HdRun.hrun]; [reflexivity|]. destruct (hlab L).
  - pose proof (hstep_v16 L x s) as K. destruct (MachH.hstep _ _ _ _ L s) as [L' s']. cbn [snd] in K. specialize (IH L' x s'). destruct (HdRun.hrun _ _ _ _ _ _ _ _ _) as [[? ?] ?]. congruence.
  - destruct L; try reflexivity. pose proof (hcomplete_v16 x s) as K. destruct (hcomplete _ _ _ _ _ _ _) as [[L' s'] x']. specialize (IH L' x' s'). destruct (HdRun.hrun _ _ _ _ _ _ _ _ _) as [[? ?] ?]. congruence.
Qed.
End V11.

(** ** The premise on the checks after the parser *)
Definition passes (v : verdict) : Prop := match v with VErr _ _ => False | _ => True end.
Record PostRead (P : mpost) : Prop := {
  pr_vsn : forall cb m u v fs f l s, FX cb f l s -> iand f 16 = v11b v -> passes (p_head P (HLine m u v) fs (n_fl f) (n_len l)) -> vsn_ok v = true;
  pr_ok : forall cb m u v fs f l s, FX cb f l s -> iand f 16 = v11b v -> m <> m_connect -> passes (p_head P (HLine m u v) fs (n_fl f) (n_len l)) ->
    p_head P (HLine m u v) fs (n_fl f) (n_len l) = VGo /\ mux_ok (find_meth m) v s fs = true
}.

Lemma iand_or16 f : iand (Int.or f (Int.repr 16)) 16 = true.
Proof.
  change 16 with (2 ^ 4). rewrite iand_bit, Int.bits_or, Int.testbit_repr by (change Int.zwordsize with 32; lia). change (Z.testbit (2 ^ 4) 4) with true. apply orb_true_r.
Qed.
Lemma fl_ok_fx f l : fl_ok f -> FX (iand f 32, iand f 64) f l ix0 /\ iand f 16 = false.
Proof.
  intros H. split; [|exact (fl_iand0 _ 16 H eq_refl)].
  constructor; cbn [ix0 ix_te ix_tec ix_chnk ix_teo ix_clen ix_upg ix_upghdr ix_ws ix_resp ix_clo ix_kal fst snd];
    [split; [exact (fl_iand f 4 H eq_refl)|reflexivity]|exact (fl_iand f 4096 H eq_refl)| | | | | |discriminate| | | |symmetry; apply orb_false_r|symmetry; apply orb_false_r]; apply (fl_iand0 f _ H); reflexivity.
Qed.

Lemma hf_iand f k : (0 < k)%N -> (k < 4)%N -> hflag k (n_fl f) = iand f (Z.of_N k).
Proof.
  intros K1 K2. unfold hflag, n_fl, iand. f_equal. pose proof (Int.unsigned_range f) as R.
  assert (Hk : Int.unsigned (Int.repr (Z.of_N k)) = Z.of_N k) by (apply Int.unsigned_repr; change Int.max_unsigned with 4294967295; lia).
  assert (E : Z.of_N (N.land (Z.to_N (Int.unsigned f)) k) = Z.land (Int.unsigned f) (Z.of_N k)) by (rewrite N2Z.inj_land, Z2N.id by lia; reflexivity).
  unfold Int.and. rewrite Hk, <- E. set (n := N.land _ k) in *.
  assert (Hn : (n <= k)%N) by (unfold n; rewrite N.land_comm; destruct k as [|[[p|p|]|[p|p|]|]], (Z.to_N (Int.unsigned f)) as [|[q|q|]]; cbn; lia || (try (destruct q; cbn; lia))).
  unfold Int.eq. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). change (Int.unsigned Int.zero) with 0.
  destruct (N.eqb_spec n 0) as [-> |N]; [reflexivity|]. rewrite zeq_false; [reflexivity|lia].
Qed.

Lemma nfl_bit f b : (b < 32)%N -> N.testbit (n_fl f) b = iand f (2 ^ Z.of_N b).
Proof.
  intros H. rewrite iand_bit by lia. unfold n_fl, Int.testbit. rewrite <- (N2Z.id b) at 1. pose proof (Int.unsigned_range f). symmetry.
  rewrite <- (Z2N.id (Int.unsigned f)) at 1 by lia. rewrite Z.testbit_of_N' by lia. reflexivity.
Qed.
Lemma v11b_ver v : vsn_ok v = true -> v11b v = ver11 v.
Proof. unfold vsn_ok. intros H. apply orb_true_iff in H as [H|H]; apply bytes_eqb_eq in H; subst v; vm_compute; reflexivity. Qed.
(** The checks after the parser do not look at "close". *)
Lemma mux_closes m v b s fs : mux_ok m v (closes b s) fs = mux_ok m v s fs.
Proof. reflexivity. Qed.

Lemma nbm (x : bytes) : nb (map o2b x) = Z.of_nat (length x).
Proof. exact (nb_x x). Qed.
Lemma firstn_own {A} (X b : list A) n : length X = n -> firstn n (X ++ b) = X.
Proof. intros <-. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r. Qed.
Section MAIN.
Variables (g : mcfg) (P : mpost).
Hypothesis OK : mcfg_ok g.
Hypothesis RD : CcRead (m_cc g).
Hypothesis PR : PostRead P.

(** On exactly the octets that the section takes. *)
Lemma whole_reads (c : bytes) n1 n2 zst p f cl bl k tbl sl0 st fl len l hs : Z.of_nat (length c) <= Int.max_signed -> 0 < nb (o2bs c) ->
  HW g (o2bs c) n1 n2 = FDone zst p f cl bl k tbl sl0 -> p = nb (o2bs c) ->
  proj_head P (WBUF g (o2bs c) n1 n2) (HW g (o2bs c) n1 n2) = Some (HrDone (Z.to_nat p) st fl len l hs) ->
  (exists x1, hap_reqline c = QDone (hl_m l, hl_u l, hl_v l) x1) /\ (hl_m l <> m_connect -> HeadIs c st len l hs /\
    (iand (m_fl g) 32 = false -> iand (m_fl g) 64 = false -> exists x1 s fs, hap_reqline c = QDone (hl_m l, hl_u l, hl_v l) x1 /\ hap_headers false ix0 x1 = HDone s fs [] /\ FlagsAre (hl_v l) s fl)).
Proof.
  intros Hm Hpos E Hp Hj. rewrite E in Hj. unfold HW, WRES in E. unfold WBUF, WX in Hj. destruct g as [hnum cc fl0 fo0 fx0]. destruct OK as [Hwf Hln Hb Hf0]. cbn [m_hnum m_cc m_fl m_fo m_fx] in *.
  destruct (fl_ok_fx fl0 Int64.zero Hf0) as (F0 & F16). set (cb := (iand fl0 32, iand fl0 64)) in *.
  assert (I0 : RI c fl0 RqBefore (rq0 fl0 fo0 fx0)).
  { unfold RI, rq0. cbn [pi flags hc]. split; [lia|]. split; [left; reflexivity|]. split; [reflexivity|]. split; [exact Hpos|apply at_0]. }
  pose proof (mrun_ri c hnum fl0 n1 _ _ I0) as J. pose proof (mrun_vi c hnum fl0 n1 RqBefore (rq0 fl0 fo0 fx0) eq_refl) as V.
  destruct (mrun (o2bs c) hnum RULES n1 RqBefore (rq0 fl0 fo0 fx0)) as [L1 s1]. cbn [fst snd] in J, V.
  destruct L1; try discriminate E.
  2: { (* HTTP/0.9: an empty version *) exfalso. destruct J as (J1 & Jf & _ & J2 & J3).
    destruct (lstep cc RULES hnum (sl s1) (o2bs c) _) as [L3 s3| |st3 s3 tbl3] eqn:E3; [destruct L3; discriminate|discriminate|]. injection E as -> E' <- <- <- <- <- <-.
    destruct (lstep_done _ _ _ _ _ _ _ _ _ E3) as ((_ & D2 & _ & D4 & _) & _). cbn [hset_pi hs_of hflags hcl] in D2, D4. rewrite V in D4. unfold VF in D4. rewrite J3 in D4. cbn [Z.eqb andb] in D4.
    assert (F3 : exists e, FX cb (hflags s3) Int64.zero e /\ iand (hflags s3) 16 = false) by (destruct D4 as [->| ->]; [exists ix0; auto|exists (closes true ix0); split; [apply fx_or32; exact F0|rewrite iand_or_ne by reflexivity; exact F16]]).
    destruct F3 as (e3 & F3 & F4). cbn [proj_head] in Hj. unfold eline in Hj. rewrite J3 in Hj. match type of Hj with context [HLine ?m ?u (opart ?a ?b 0)] => change (opart a b 0) with (@nil Init.Byte.byte) in Hj; set (m' := m) in *; set (u' := u) in * end.
    assert (Vo : vsn_ok [] = true); [|discriminate Vo].
    match type of Hj with context [p_head P ?ln ?fs _ _] => apply (pr_vsn P PR cb m' u' [] fs (hflags s3) (hcl s3) e3 ltac:(rewrite D2; exact F3) F4) end.
    destruct (p_head P _ _ _ _); [exact I|exact I|discriminate]. }
  destruct J as (J1 & _ & _ & J2 & JM & JU & JV & JR). cbn [VI] in V. set (i := pi s1) in *. set (sk := Mach.sk s1) in *.
  destruct JM as (M1 & M2 & M3 & M4 & M5). destruct JU as (U1 & U2 & U3). destruct JV as (V1 & V2 & V3). set (sl1 := sl s1) in *.
  rewrite (vf_v11 c fl0 sl1) in V by lia.
  assert (Fx : FX cb (flags s1) Int64.zero ix0 /\ iand (flags s1) 16 = v11b (segV c sl1)).
  { rewrite V. destruct (v11b _); [|auto]. split; [|apply iand_or16].
    destruct F0 as [[A A'] B C D E0 F G H I J K Oc Ok]. constructor; rewrite ?iand_or_ne by reflexivity; auto. }
  destruct Fx as (Fx & Fv).
  assert (R0 : RInv cb c (at_ c i) sk i HdrFirst' (o2bs c) (hs_of Int64.zero Int64.zero s1)).
  { exists c. split; [reflexivity|]. split; [reflexivity|]. split; [|split; [reflexivity|cbn; lia]]. split; [cbn [hs_of hpi]; fold i; lia|]. exists ix0, []. split; [|split; [intros _; cbn [hs_of hl hpi]; fold i; split; [reflexivity|lia]|]].
    - constructor; cbn [hs_of hl hhc hflags hcl hidx hsol length]; auto. reflexivity.
    - cbn [HB hs_of hpi]. fold i. unfold HAt, hap_headers. do 2 f_equal. unfold at_. rewrite length_skipn. reflexivity. }
  pose proof (hrun_ri cb c (at_ c i) hnum cc sk i ltac:(lia) Hwf Hln RD Hm n2 _ _ _ R0) as Q. pose proof (hrun_v16 hnum cc sk RD n2 HdrFirst' (o2bs c) (hs_of Int64.zero Int64.zero s1)) as Q16.
  destruct (HdRun.hrun hnum Int.zero RULES sk cc n2 HdrFirst' (o2bs c) _) as [[L2 s2] X2]. cbn [snd] in Hj. cbn [hs_of hflags] in Q16.
  destruct L2; try discriminate E.
  destruct (lstep cc RULES hnum sl1 X2 s2) as [L3 s3| |st3 s3 tbl3] eqn:E3; [destruct L3; discriminate|discriminate|]. injection E as -> E' <- <- <- <- <- <-.
  destruct Q as (Y & -> & Ly & (Qi & e & acc & Cm2 & _ & (Q1 & Q2 & Q3)) & (B1 & B2)).
  assert (Sg : forall a b, 0 <= a -> b <= i -> seg Y a b = seg c a b).
  { intros a b Ha Hb'. unfold seg. destruct (Z_le_gt_dec a b) as [Lab|G]; [|replace (Z.to_nat (b - a)) with O by lia; reflexivity].
    assert (T : forall W : bytes, firstn (Z.to_nat (b - a)) (skipn (Z.to_nat a) W) = firstn (Z.to_nat (b - a)) (skipn (Z.to_nat a) (firstn (Z.to_nat i) W))).
    { intros W. rewrite skipn_firstn_comm, firstn_firstn. f_equal. lia. }
    rewrite (T Y), (T c), B1. reflexivity. }
  assert (Nb : nb (o2bs Y) = nb (o2bs c)) by (rewrite !nb_x, Ly; reflexivity).
  assert (P1 : hpi s3 = hpi s2 + 1) by (destruct (lstep_done _ _ _ _ _ _ _ _ _ E3) as ((D & _) & _); exact D).
  assert (Pp : p = hpi s2 + 1) by congruence.
  assert (Ln : eline (firstn (Z.to_nat p) (o2bs Y)) sl1 = HLine (segM c sl1) (segU c sl1) (segV c sl1)).
  { unfold eline. rewrite !(opart_seg Y) by lia. rewrite !Sg by lia. reflexivity. }
  cbn [proj_head] in Hj. rewrite Ln in Hj.
  assert (El : l = HLine (segM c sl1) (segU c sl1) (segV c sl1)) by (destruct (p_head P _ _ _ _); [| |discriminate]; injection Hj as _ _ _ <- _; reflexivity).
  split; [rewrite El; eexists; exact JR|]. intros Nm. rewrite El in Nm. cbn [hl_m] in Nm.
  destruct (lstep_ok cb Y sk cc hnum RD ltac:(rewrite Ly; exact Hm) s2 e acc sl1 (segM c sl1) zst s3 _ Cm2 Qi Q2 ltac:(lia) U2 ltac:(lia) M5 Nm E3) as (y & addh & C & _ & Uc & Ef & F3 & F4 & Te).
  assert (y = []) as ->.
  { pose proof (cur_lt _ _ _ _ C) as [_ L]. destruct y; [reflexivity|cbn [length] in L]. rewrite nb_x in Nb, Hp. rewrite nb_x in Nb. lia. }
  rewrite Sg in Uc by lia. fold (segU c sl1) in Uc. pose proof (Q3 _ C) as Hh.
  rewrite Pp in Hj. rewrite Ef in Hj.
  assert (Fw : iand (hflags s3) 16 = v11b (segV c sl1)) by congruence.
  assert (Ps : passes (p_head P (HLine (segM c sl1) (segU c sl1) (segV c sl1)) (rev acc ++ addh) (n_fl (hflags s3)) (n_len (hcl s3)))) by (destruct (p_head P _ _ _ _); [exact I|exact I|discriminate]).
  destruct (pr_ok P PR _ _ _ _ _ _ _ _ F3 Fw Nm Ps) as (Go & Mo). pose proof (pr_vsn P PR _ _ _ _ _ _ _ _ F3 Fw Ps) as Vo. rewrite mux_closes in Mo.
  rewrite Go in Hj. injection Hj as <- <- <- <- <-.
  assert (Hc : hflag F_CLEN (n_fl (hflags s3)) = match ix_clen e with Some _ => true | None => false end) by (rewrite hf_iand by reflexivity; exact (fx_cl _ _ _ _ F3)).
  split; [|intros C1 C2; exists (at_ c i), e, (rev acc); cbn [hl_m hl_u hl_v]; split; [exact JR|]; split; [exact Hh|]; unfold FlagsAre; rewrite !nfl_bit by lia;
    pose proof (fx_clo _ _ _ _ F3) as K1; pose proof (fx_kal _ _ _ _ F3) as K2; cbn [cb fst snd closes set_conn ix_clo ix_kal] in K1, K2; rewrite C1 in K1; rewrite C2 in K2; cbn [orb] in K1, K2;
    change (2 ^ Z.of_N 4) with 16; change (2 ^ Z.of_N 5) with 32; change (2 ^ Z.of_N 6) with 64; rewrite <- (v11b_ver _ Vo); split; [exact Fw|]; split; [rewrite K1; do 3 f_equal; congruence|exact K2]].
  exists (at_ c i), e, (rev acc), addh. cbn [hl_m hl_u hl_v]. split; [exact JR|]. split; [exact Hh|]. split; [exact Uc|]. split; [reflexivity|]. split; [exact Vo|]. split; [exact Mo|].
  unfold body_is, next_st. rewrite Hc. destruct (ix_te e).
  - destruct Te as (T1 & T2 & T3). rewrite T3. auto.
  - rewrite Te. cbn [Z.eqb Pos.eqb]. pose proof (fx_len _ _ _ _ F3) as Fl. cbn [closes set_conn ix_clen] in Fl. destruct (ix_clen e) as [m|]; [split; [reflexivity|exact (Fl _ eq_refl)]|reflexivity].
Qed.

(** Any buffer: what follows the section does not matter ([HW_own]). *)
Lemma mach_whole (c b : bytes) st fl len l hs : st_head (mach_stages g P) (c ++ b) (HrDone (length c) st fl len l hs) -> (Z.of_nat (length c) <= 2147483647)%Z ->
  (exists x1, hap_reqline c = QDone (hl_m l, hl_u l, hl_v l) x1) /\ (hl_m l <> m_connect -> HeadIs c st len l hs /\
    (iand (m_fl g) 32 = false -> iand (m_fl g) 64 = false -> exists x1 s fs, hap_reqline c = QDone (hl_m l, hl_u l, hl_v l) x1 /\ hap_headers false ix0 x1 = HDone s fs [] /\ FlagsAre (hl_v l) s fl)).
Proof.
  intros H Hn. cbn [st_head mach_stages] in H. destruct (c ++ b) as [|a0 x0] eqn:Ew; [discriminate H|]. rewrite <- Ew in H.
  assert (Nw : c ++ b <> []) by congruence. clear Ew a0 x0. apply (mach_head_ne g P _ _ Nw) in H. destruct H as (n1 & n2 & H).
  assert (Px : 0 < nb (map o2b (c ++ b))) by (rewrite nbm; destruct (c ++ b); [contradiction Nw; reflexivity|cbn [length]; lia]).
  destruct (head_done g P OK _ _ _ _ _ _ _ _ _ Px H) as (zst & p & f & cl & bl & k & tbl & sl0 & E & En & Hp & _). rewrite nbm in Hp.
  assert (Pc : p = nb (map o2b c)) by (rewrite nbm; lia).
  rewrite map_app in E, H. rewrite E in H. rewrite Pc in E. assert (Pc0 : 0 < nb (map o2b c)) by lia. destruct (HW_own g OK _ _ _ _ _ _ _ _ _ _ _ Pc0 E) as (Xc & Lx & Q).
  destruct (Q (map o2b b)) as (_ & Bb). destruct (Q []) as (E0 & B0). rewrite app_nil_r in E0, B0. rewrite app_nil_r in B0.
  assert (Lf : forall z, firstn (Z.to_nat p) (Xc ++ z) = Xc) by (intros z; apply firstn_own; rewrite Lx, length_map; lia).
  assert (H0 : proj_head P (WBUF g (map o2b c) n1 n2) (HW g (map o2b c) n1 n2) = Some (HrDone (Z.to_nat p) st fl len l hs)).
  { rewrite E0, B0. rewrite <- Pc. rewrite Bb in H. cbn [proj_head] in *. rewrite Lf in H. pose proof (Lf []) as L0. rewrite app_nil_r in L0. rewrite L0. rewrite <- En in H |- *. exact H. }
  exact (whole_reads c n1 n2 _ _ _ _ _ _ _ _ _ _ _ _ _ Hn Pc0 E0 eq_refl ltac:(rewrite <- Pc; exact H0)).
Qed.
Theorem mach_reads : HeadReads (mach_stages g P).
Proof. intros c b st fl len l hs H Hn. destruct (mach_whole _ _ _ _ _ _ _ H Hn) as (E & Is). split; [exact E|]. intros N. exact (proj1 (Is N)). Qed.
(** IV314-IV316: the flags too, for a call that finds neither bit set. *)
Theorem mach_flags : iand (m_fl g) 32 = false -> iand (m_fl g) 64 = false -> HeadFlags (mach_stages g P).
Proof. intros C1 C2 c b st fl len l hs H Hn N. destruct (mach_whole _ _ _ _ _ _ _ H Hn) as (_ & Is). exact (proj2 (Is N) C1 C2). Qed.
End MAIN.
