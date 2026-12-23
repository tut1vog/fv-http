(** * IV124, IV125: the fields of the stage are what C memory holds

    [H1Main.FPOST] gives, at the return of [h1_headers_to_hdr_list], the
    table of pointers and lengths and what the buffer holds ([WBUF], with
    the values of Connection and Upgrade as rewritten).  Here the two are
    put together: every field that [MachStage.proj_head] gives the stage is
    what one reads in C memory through the pointers of its table entry
    ([fields_read]), and the same for the start line ([line_read]).  For
    this the entries must lie inside the octets the call consumed
    ([HW_table]), which the invariants of the machine give.

    One name is not in the buffer: a Host field made from the authority of
    the request target has the C string "host" as its name ([NmHost]). *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach Lbl RqBase RqRun MachH HdBase MachC HdCBase HdC UriM MachL Locs LastBase LastTac LastHost
  HdRunM HdRun H1Run Epi H1Main MachExt MachRun MachSim MachStage UriFn2.
From HapFV Require HapOct HapState.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

(** ** Where the entries of the table point *)
Definition rin (N a l : Z) : Prop := 0 <= a /\ 0 <= l /\ a + l <= N.
Definition ent_in (N : Z) (en : ent) : Prop :=
  match en with
  | EBuf (np, nl, vp, vl) => rin N np nl /\ rin N vp vl
  | EHost vp vl => rin N vp vl
  | ETerm _ => False
  end.
Definition hl_in (N : Z) (l : list hdrent) : Prop := Forall (fun h => ent_in N (EBuf h)) l.
(** The entries, then the empty one that ends the table. *)
Definition tbl_in (N : Z) (tbl : list ent) : Prop := exists es q, tbl = es ++ [ETerm q] /\ Forall (ent_in N) es.

Lemma rin_le N M a l : rin N a l -> N <= M -> rin M a l.
Proof. unfold rin. lia. Qed.
Lemma hl_tbl N l q : hl_in N l -> tbl_in N (map EBuf l ++ [ETerm q]).
Proof. intros H. exists (map EBuf l), q. split; [reflexivity|]. apply Forall_map. exact H. Qed.

(** *** The names of the header section *)
Section NAMES.
Variables (hnum h1st rules : int) (sk : Z) (cc : ccs).
Hypothesis Hwf : ccs_wf cc.
Hypothesis Hlen : ccs_len cc.
Local Notation HI := (HINV sk hnum).
Local Notation run := (hrun hnum h1st rules sk cc).
Local Notation hcmp := (hcomplete cc sk rules h1st hnum).

Lemma hstep_hl X L s : hl (snd (hstep X sk rules h1st L s)) = hl s.
Proof. destruct L; cbv [hstep hval2 heat hharden]; cbv zeta; cases_if; reflexivity. Qed.
Lemma htail_hl X s : hl (snd (htail sk X s)) = hl s.
Proof. unfold htail. cbv zeta. cases_if; reflexivity. Qed.

Lemma hcomplete_hl X s : HI Complete X s -> hl_in (nb X) (hl s) -> fst (fst (hcmp X s)) <> HInvalid -> fst (fst (hcmp X s)) <> HUnsup ->
  hl_in (nb X) (hl (snd (fst (hcmp X s)))).
Proof.
  intros (HC & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5) Hh. pose proof HC as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4).
  unfold hcomplete. cbv zeta.
  pose proof (trim1_range sk X (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia)) as Hsov.
  set (sov := trim1 sk X _ (hsov s) (heol s)) in *.
  pose proof (trim2_range sk X (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia)) as Heol.
  set (eol := trim2 sk X _ (heol s) sov) in *.
  cbn [hhc hsol hcol hset_sov hset_eol]. destruct (Int.unsigned hnum <=? hhc s); [intros _ _; exact Hh|].
  set (s0 := hset_sov (hset_eol s eol) sov).
  pose proof (hbody_dinv rules h1st cc Hwf X s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov) ltac:(lia) ltac:(lia) ltac:(unfold nb in *; lia)) as D.
  destruct (hbody cc rules h1st X s0 (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov)) as [s' X'|s' X' [vp vl]|L s' X']; cbn [dinv] in D.
  - destruct D as (_ & _ & _ & _ & _ & _ & _ & D & _). pose proof (htail_hl X' s') as T. destruct (htail sk X' s'). cbn [fst snd] in *. rewrite T, D. intros _ _. exact Hh.
  - destruct D as (_ & _ & _ & _ & _ & _ & _ & D & _ & D1 & D2 & D3).
    match goal with |- context [htail sk X' ?s3] => pose proof (htail_hl X' s3) as T; destruct (htail sk X' s3) end. cbn [fst snd hadd hl] in *. rewrite T, D. intros _ _.
    apply Forall_app. split; [exact Hh|]. constructor; [|constructor]. unfold ent_in, rin, nb in *. lia.
  - destruct D as ([-> | ->] & _); cbn [fst]; congruence.
Qed.

Lemma hrun_hl n : forall L X s, HI L X s -> hl_in (nb X) (hl s) -> fst (fst (run n L X s)) = LastLf' ->
  hl_in (nb X) (hl (snd (fst (run n L X s)))).
Proof.
  induction n as [|n IH]; intros L X s H Hh; [cbn; auto|].
  destruct (hstop L) eqn:Es; [rewrite hrun_stop by exact Es; auto|].
  destruct (hstop_cases _ Es) as [E|E].
  - rewrite hrun_S by exact E. apply IH; [exact (hinv_step sk rules h1st hnum L X s E H)|]. rewrite hstep_hl. exact Hh.
  - subst L. rewrite hrun_C. intros K.
    pose proof (hcomplete_len sk rules h1st hnum cc Hlen X s H) as Hl. assert (Nb : nb (snd (hcmp X s)) = nb X) by (unfold nb; lia).
    rewrite <- Nb. apply IH; [exact (hinv_cmp sk rules h1st hnum cc Hwf Hlen X s H)| |exact K]. rewrite Nb.
    apply hcomplete_hl; [exact H|exact Hh|..]; intros G; rewrite G, hrun_stop in K by reflexivity; discriminate.
Qed.
End NAMES.

(** *** The last line *)
Section LAST.
Variables (cc : ccs) (rules hnum : int) (l : sls) (X : list byte).

Lemma ltail_tbl s tbl st s' t : ltail rules s tbl = LDone st s' t -> t = tbl.
Proof. unfold ltail, hharden. cases_if; intros H; inversion H; reflexivity. Qed.

Lemma port_rin a n pa pl : port_m X a n = Some (pa, pl) -> 0 <= a -> 0 <= n -> 0 <= pl /\ pl + 1 <= n.
Proof.
  unfold port_m. intros H A N. destruct (n =? 0) eqn:E0; [discriminate|]. apply Z.eqb_neq in E0.
  assert (R : a <= nd_back X (Z.to_nat n) a (a + n) <= a + n - 1).
  { split; [apply nd_back_range; lia|]. destruct (Z.to_nat n) as [|f] eqn:Ef; [lia|]. cbn [nd_back].
    destruct (a <? a + n) eqn:E; [|apply Z.ltb_ge in E; lia]. destruct (isdigit_z _); [|lia].
    pose proof (nd_back_range X f a (a + n - 1) ltac:(lia)). lia. }
  destruct (negb _); [discriminate|]. destruct (_ =? a + n); injection H as <- <-; lia.
Qed.

Lemma Forall_firstn {A} (Q : A -> Prop) i (h : list A) : Forall Q h -> Forall Q (firstn i h).
Proof. intros H. rewrite <- (firstn_skipn i h) in H. apply Forall_app in H. tauto. Qed.
Lemma Forall_skipn {A} (Q : A -> Prop) i (h : list A) : Forall Q h -> Forall Q (skipn i h).
Proof. intros H. rewrite <- (firstn_skipn i h) in H. apply Forall_app in H. tauto. Qed.
Lemma set_hvl_in N h i v : hl_in N h -> 0 <= v <= snd (nth i h (0, 0, 0, 0)) -> hl_in N (set_hvl h i v).
Proof.
  intros H V. unfold set_hvl. destruct (nth_error h i) as [[[[a b] c] d]|] eqn:N0; [|exact H].
  assert (E : nth i h (0, 0, 0, 0) = (a, b, c, d)) by (apply nth_error_nth; exact N0). rewrite E in V. cbn [snd] in V.
  pose proof (proj1 (Forall_forall _ _) H _ (nth_error_In _ _ N0)) as Q. cbn in Q.
  apply Forall_app. split; [apply Forall_firstn; exact H|]. cbn [app]. constructor; [cbn; unfold rin in *; lia|apply Forall_skipn; exact H].
Qed.

Lemma ladd_tbl N sch aa al s ret tbl st s' t : ladd rules hnum X sch aa al s ret tbl = LDone st s' t ->
  hl_in N (hl s) -> rin N aa al -> tbl_in N tbl -> tbl_in N t.
Proof.
  unfold ladd. intros H Hh Ha Ht. destruct (_ && _ && _); [|apply ltail_tbl in H; subst t; exact Ht].
  destruct (_ <=? _); [discriminate|]. apply ltail_tbl in H. subst t.
  exists (map EBuf (hl s) ++ [EHost aa (match port_m X aa al with Some (pa, pl) => if defport_m X (sch_bytes X sch) pa pl then al - (pl + 1) else al | None => al end)]), (hsol s).
  split; [rewrite <- app_assoc; reflexivity|]. apply Forall_app. split; [apply Forall_map; exact Hh|]. constructor; [|constructor].
  cbn [ent_in]. unfold rin in *. destruct (port_m X aa al) as [[pa pl]|] eqn:Ep; [|lia].
  destruct (port_rin _ _ _ _ Ep ltac:(lia) ltac:(lia)). destruct (defport_m _ _ _ _); lia.
Qed.

Lemma lstep_tbl N s st s' t : lstep cc rules hnum l X s = LDone st s' t ->
  hl_in N (hl s) -> rin N (up l) (ul l) -> tbl_in N t.
Proof.
  unfold lstep. cbv zeta. intros H Hh Hu. pose proof Hu as Hu'. unfold rin in Hu'.
  destruct (negb _); [discriminate|]. destruct (_ <=? _); [discriminate|]. destruct (iand _ _); [discriminate|].
  destruct (ul l =? 0); [discriminate|]. cbn [hl hhc hset_pi hsol] in *. pose proof (hl_tbl N (hl s) (hsol s) Hh) as Ht.
  destruct (_ =? 42). { destruct (_ || _); [discriminate|]. apply ltail_tbl in H. subst t. exact Ht. }
  destruct (_ =? 47). { destruct (_ =? 7); [discriminate|]. apply ltail_tbl in H. subst t. exact Ht. }
  destruct (scheme_m X (up l) (ul l)) as [[sa k]|] eqn:Es.
  - destruct (scheme_m_range _ _ _ _ _ Es) as (_ & K). destruct (auth_m X (up l + k) (ul l - k)) as [aa al] eqn:Ea.
    destruct (auth_rng X (up l + k) (ul l - k) aa al ltac:(lia) Ea) as (A1 & A2 & A3). destruct (auth_c cc _); [discriminate|]. destruct (_ =? 7); [discriminate|].
    destruct (_ && _); [discriminate|]. destruct (_ <? 0); [discriminate|]. eapply ladd_tbl; [exact H|exact Hh|unfold rin in *; lia|exact Ht].
  - destruct (auth_m X (up l) (ul l)) as [aa al] eqn:Ea. destruct (auth_rng X (up l) (ul l) aa al ltac:(lia) Ea) as (A1 & A2 & A3).
    destruct (auth_c cc _); [discriminate|]. destruct (negb (_ =? 7)); [discriminate|].
    assert (V : forall v, snd (vconn_m X None aa al (host_of (hset_pi s (hpi s + 1)))) = v ->
      hl_in N (hl (match v with Some (_, hl') => hset_hl (hset_pi s (hpi s + 1)) (set_hvl (hl s) (Z.to_nat (hidx s)) hl') | None => hset_pi s (hpi s + 1) end))).
    { intros v <-. unfold host_of. cbn [hidx hl hset_pi]. destruct (hidx s =? -1); [rewrite vconn_snd_none; exact Hh|].
      destruct (nth (Z.to_nat (hidx s)) (hl s) (0, 0, 0, 0)) as [[[np nl] hp] hln] eqn:En.
      destruct (vconn_snd X aa al hp hln) as (hl' & -> & V). cbn [hl hset_hl].
      assert (Q : 0 <= hp /\ 0 <= hln).
      { destruct (Nat.lt_ge_cases (Z.to_nat (hidx s)) (length (hl s))) as [G|G].
        - pose proof (proj1 (Forall_forall _ _) Hh _ (nth_In _ (0, 0, 0, 0) G)) as Q. rewrite En in Q. cbn in Q. unfold rin in Q. lia.
        - rewrite nth_overflow in En by exact G. injection En as <- <- <- <-. lia. }
      apply set_hvl_in; [exact Hh|]. rewrite En. cbn [snd].
      destruct V as [-> | (pa & pl & Ep & ->)]; [lia|]. destruct (port_rin _ _ _ _ Ep); lia. }
    destruct (vconn_m X None aa al _) as [ret host'] eqn:Ev. specialize (V _ eq_refl). cbn [snd] in V.
    destruct (_ <? 0); [discriminate|]. eapply ladd_tbl; [exact H|exact V|unfold rin in *; lia|]. 
    destruct host' as [[? hl']|]; cbn [hl hsol hset_hl hset_pi] in *; apply hl_tbl; exact V.
Qed.
End LAST.

(** *** A finished run *)
Section TBL.
Variable g : mcfg.
Hypothesis OK : mcfg_ok g.

(** The entries of the table and the start line lie inside the octets the
    call consumed. *)
Theorem HW_table x n1 n2 st p fl cl bl k tbl l : 0 < nb x -> HW g x n1 n2 = FDone st p fl cl bl k tbl l ->
  tbl_in p tbl /\ rin p (mp l) (ml l) /\ rin p (up l) (ul l) /\ rin p (vp l) (vl l).
Proof.
  intros Hx0 E0. pose proof (HW_good g OK x n1 n2 Hx0) as G. rewrite E0 in G. destruct G as (Gp & _).
  (* the run on the consumed octets alone *)
  rewrite <- (firstn_skipn (Z.to_nat p) x) in E0. set (c := firstn (Z.to_nat p) x) in *.
  assert (Nc : nb c = p) by (unfold nb, c in *; rewrite length_firstn; lia). rewrite <- Nc in E0.
  assert (Hc0 : 0 < nb c) by lia. destruct (HW_own g OK _ _ _ _ _ _ _ _ _ _ _ Hc0 E0) as (Xc & _ & Q). destruct (Q []) as (E & _). clear Q Xc E0. rewrite app_nil_r in E.
  assert (Hc : 0 < nb c) by lia. rewrite Nc in E. clearbody c.
  unfold HW, WRES in E. destruct (inv0 g c Hc) as [I1 I2].
  pose proof (mrun_inv c (m_hnum g) RULES n1 _ _ I1 I2) as J. cbv zeta in J.
  destruct (mrun c (m_hnum g) RULES n1 RqBefore _) as [L1 s1]. cbn [fst snd] in J. destruct L1; try discriminate E.
  - pose proof (hsof_inv g c s1 J) as Hh. destruct J as (_ & _ & _ & W). unfold WF in W.
    pose proof (hrun_hl (m_hnum g) Int.zero RULES (sk s1) (m_cc g) (mo_wf g OK) (mo_len g OK) n2 _ _ _ Hh ltac:(constructor)) as K.
    pose proof (hrun_keep (m_hnum g) Int.zero RULES (sk s1) (m_cc g) (mo_wf g OK) (mo_len g OK) n2 _ _ _ Hh) as (_ & Kl).
    destruct (hrun _ _ _ _ _ n2 _ c _) as [[L2 s2] X2]. cbn [fst snd] in *. destruct L2; try discriminate E. specialize (K eq_refl).
    destruct (lstep (m_cc g) RULES (m_hnum g) (sl s1) X2 s2) as [L3 s3| |st3 s3 tbl3] eqn:E3; [destruct L3; discriminate E|discriminate E|].
    injection E; intros El Et _ _ _ _ _ _. subst tbl l. rewrite Nc in *. split; [|unfold rin; lia].
    eapply lstep_tbl; [exact E3|exact K|unfold rin; lia].
  - destruct J as (_ & _ & _ & W). unfold WF in W.
    destruct (lstep (m_cc g) RULES (m_hnum g) (sl s1) c _) as [L3 s3| |st3 s3 tbl3] eqn:E3; [destruct L3; discriminate E|discriminate E|].
    injection E; intros El Et _ _ _ _ _ _. subst tbl l. rewrite Nc in *. split; [|unfold rin; lia].
    eapply lstep_tbl; [exact E3|constructor|unfold rin; lia].
Qed.
End TBL.

(** ** Reading the memory *)
Import HapFV.HapState.

(** A [struct ist] at [(b, o)] whose pointer goes to [(pb, po)] and whose
    length is that of [v], with the octets [v] there. *)
Definition ist_at (m : mem) (b : block) (o : Z) (pb : block) (po : Z) (v : HapFV.HapOct.octs) : Prop :=
  Mem.load Mptr m b o = Some (Vptr pb (Ptrofs.repr po)) /\
  Mem.load Mint64 m b (o + 8) = Some (Vlong (Int64.repr (Z.of_nat (length v)))) /\
  Mem.loadbytes m pb po (Z.of_nat (length v)) = Some (map Byte (map o2b v)).


Lemma opart_len c p l : rin (nb c) p l -> Z.of_nat (length (opart c p l)) = l.
Proof. intros (A & B & C). unfold opart. rewrite length_map. apply sub_len; unfold nb in *; lia. Qed.

Lemma loadbytes_part m b o X p l : Mem.loadbytes m b o (nb X) = Some (map Byte X) -> rin (nb X) p l ->
  Mem.loadbytes m b (o + p) l = Some (map Byte (MachC.sub X p l)).
Proof.
  intros H (A & B & C). unfold nb in *.
  replace (Z.of_nat (length X)) with (p + (l + (Z.of_nat (length X) - p - l))) in H by lia.
  apply Mem.loadbytes_split in H; [|lia..]. destruct H as (b1 & b2 & H1 & H2 & E).
  apply Mem.loadbytes_split in H2; [|lia..]. destruct H2 as (b3 & b4 & H3 & H4 & ->).
  rewrite H3. f_equal. pose proof (Mem.loadbytes_length _ _ _ _ _ H1) as L1. pose proof (Mem.loadbytes_length _ _ _ _ _ H3) as L3.
  unfold MachC.sub. rewrite <- firstn_map, <- skipn_map, E, skipn_app, <- L1, skipn_all, Nat.sub_diag. cbn [app skipn].
  rewrite firstn_app, <- L3, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

(** Two cells of a region. *)
Lemma ist_cells m p b o pre pb po l post :
  m |= mb p b o (cmv (pre ++ [(Mptr, Vptr pb (Ptrofs.repr po)); (Mint64, Vlong (Int64.repr l))] ++ post)) -> (8 | o + Z.of_nat (length (cmv pre))) ->
  Mem.load Mptr m b (o + Z.of_nat (length (cmv pre))) = Some (Vptr pb (Ptrofs.repr po)) /\
  Mem.load Mint64 m b (o + Z.of_nat (length (cmv pre)) + 8) = Some (Vlong (Int64.repr l)).
Proof.
  intros H A. pose proof H as (B1 & B2 & _). rewrite !cmv_app, !length_app in B2. cbn [cmv] in B2.
  set (k := length (cmv pre)) in *.
  assert (E1 : cmv (pre ++ [(Mptr, Vptr pb (Ptrofs.repr po)); (Mint64, Vlong (Int64.repr l))] ++ post) =
    cmv pre ++ cmv [(Mptr, Vptr pb (Ptrofs.repr po)); (Mint64, Vlong (Int64.repr l))] ++ cmv post) by (rewrite !cmv_app; reflexivity).
  rewrite E1 in H. apply mb_sub in H. fold k in H.
  pose proof (mb_loadv m p b (o + Z.of_nat k) _ 0 Mptr (Vptr pb (Ptrofs.repr po)) [] _ H eq_refl ltac:(rewrite Z.add_0_r; exact A)) as L1.
  pose proof (mb_loadv m p b (o + Z.of_nat k) _ 8 Mint64 (Vlong (Int64.repr l)) _ [] H eq_refl ltac:(change (align_chunk Mint64) with 8; apply Z.divide_add_r; [exact A|exists 1; reflexivity])) as L2.
  assert (L16 : length (cmv [(Mptr, Vptr pb (Ptrofs.repr po)); (Mint64, Vlong (Int64.repr l))]) = 16%nat) by (rewrite cmv_length; reflexivity).
  rewrite L16 in B2.
  cbn [Mem.loadv] in L1, L2. rewrite Z.add_0_r in L1. rewrite Ptrofs.unsigned_repr in L1, L2 by (unfold Ptrofs.max_unsigned; lia).
  change (Z.of_nat 8) with 8 in L2. change (size_chunk Mptr) with 8 in L1. change (size_chunk Mint64) with 8 in L2.
  destruct (zle _ _) in L1; [|lia]. destruct (zle _ _) in L2; [|lia]. split; [exact L1|exact L2].
Qed.

(** What a table entry holds in memory, for the field [(nm, v)]. *)
Inductive name_at (m : mem) (b : block) (o : Z) (bb : block) (so : Z) (np : Z) (nm : HapFV.HapOct.octs) : Prop :=
| NmBuf : ist_at m b o bb (so + np) nm -> name_at m b o bb so np nm
| NmHost : nm = map b2o s_host -> Mem.load Mptr m b o = Some (Vptr 26%positive (Ptrofs.repr 0)) ->
    Mem.load Mint64 m b (o + 8) = Some (Vlong (Int64.repr 4)) -> name_at m b o bb so np nm.

Section READ.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (pbuf : permission) (slp : option (block * Z)) (Rc : list massert).
Variables (bm : block) (om : Z) (h_ec h_es : int) (hb : block) (ho : Z).
Hypothesis Hbb : Mem.valid_block m0 bb.
Hypothesis Hhb : Mem.valid_block m0 hb.
Hypothesis Hho : (8 | ho).
Hypothesis Hfr : forall id ty, In (id, ty) (fn_vars fmain) -> ~ Mem.valid_block m0 (bf id).
Local Notation FPOST := (FPOST kc bf m0 fpw bb so pbuf slp Rc bm om h_ec h_es hb ho).

Lemma not_local p b o L : Mem.valid_block m0 b -> (0 < length L)%nat ->
  forall id ty L', In (id, ty) (fn_vars fmain) -> mb p b o L <> mb Freeable (bf id) 0 L'.
Proof. intros Hv Hl id ty L' Hin E. apply mb_blk in E; [|exact Hl]. subst b. exact (Hfr _ _ Hin Hv). Qed.

Lemma In_seps m R a : m |= seps R -> In a R -> m |= a.
Proof. intros H Hi. apply In_nth_error in Hi. destruct Hi as [i Hi]. exact (seps_nth _ _ _ _ H Hi). Qed.

(** The buffer at the return holds [X]: after a wait and after an error as
    after the end. *)
Theorem fpost_buffer X f S : X <> [] -> f <> FNone -> FPOST X f S ->
  exists v m', S = Returnstate v kc m' /\ Mem.loadbytes m' bb so (nb X) = Some (map Byte X).
Proof.
  intros Hx Hf HP.
  assert (H : exists rv H1 SL R, In (mb pbuf bb so (map Byte X)) R /\ EPOST kc bf m0 fpw bm om slp Rc rv H1 SL R S).
  { destruct f as [rv st p fl cl bl err l|st p fl cl bl sk tbl l|]; [| |congruence]; unfold H1Main.FPOST in HP.
    - destruct HP as (R & Hi & HP). do 4 eexists. split; [exact Hi|exact HP].
    - destruct HP as (R & ht & Hi & HP). do 4 eexists. split; [|exact HP]. right; exact Hi. }
  destruct H as (rv & H1 & SL & R & Hi & m' & -> & R' & Hm & _ & _ & Hk). do 2 eexists. split; [reflexivity|].
  assert (Hin : In (mb pbuf bb so (map Byte X)) R').
  { apply Hk; [apply in_or_app; left; exact Hi|]. intros id ty L Ht. apply (not_local _ _ _ _ Hbb) with (ty := ty); [|exact Ht].
    rewrite length_map. destruct X; [congruence|cbn; lia]. }
  destruct (In_seps _ _ _ (minv_seps _ _ _ _ Hm) Hin) as (_ & _ & [Hl _]). rewrite length_map in Hl. exact Hl.
Qed.

Lemma ent_len en : length (cmv (ent_c bb so 0 en)) = 32%nat.
Proof. destruct en as [[[[? ?] ?] ?]| |]; reflexivity. Qed.
Lemma ent_len_sk sk en : length (cmv (ent_c bb so sk en)) = 32%nat.
Proof. destruct en as [[[[? ?] ?] ?]| |]; reflexivity. Qed.
Lemma tbl_len sk tbl : length (cmv (tbl_c bb so sk tbl)) = (32 * length tbl)%nat.
Proof. unfold tbl_c. induction tbl as [|en tbl IH]; [reflexivity|]. cbn [flat_map]. rewrite cmv_app, length_app, ent_len_sk, IH. cbn [length]. lia. Qed.

Lemma efields_nth c es N : Forall (ent_in N) es -> forall i f, nth_error (efields c es) i = Some f ->
  exists en, nth_error es i = Some en /\ ent_in N en /\ efield c en = [f].
Proof.
  induction 1 as [|en es He _ IH]; intros i f H; [destruct i; discriminate|].
  change (efields c (en :: es)) with (efield c en ++ efields c es) in H.
  assert (E : exists f0, efield c en = [f0]) by (destruct en as [[[[? ?] ?] ?]| |]; cbn in *; eauto; contradiction).
  destruct E as [f0 E]. rewrite E in H. destruct i as [|i]; cbn [app nth_error] in H.
  - injection H as <-. exists en. auto.
  - destruct (IH _ _ H) as (en' & A & B & C). exists en'. auto.
Qed.
Lemma efields_len c es N : Forall (ent_in N) es -> length (efields c es) = length es.
Proof.
  induction 1 as [|en es He _ IH]; [reflexivity|]. change (efields c (en :: es)) with (efield c en ++ efields c es).
  rewrite length_app, IH. destruct en as [[[[? ?] ?] ?]| |]; try reflexivity. contradiction.
Qed.

(** One [struct ist] of the table or of the start line. *)
Lemma part_at m b o X p a l : Mem.loadbytes m bb so (nb X) = Some (map Byte X) -> 0 <= p <= nb X -> rin p a l ->
  Mem.load Mptr m b o = Some (Vptr bb (Ptrofs.repr (so + a))) -> Mem.load Mint64 m b (o + 8) = Some (Vlong (Int64.repr l)) ->
  ist_at m b o bb (so + a) (opart (firstn (Z.to_nat p) X) a l).
Proof.
  intros HX Hp Hr L1 L2. set (c := firstn (Z.to_nat p) X).
  assert (Nc : nb c = p) by (unfold nb, c in *; rewrite length_firstn; lia).
  assert (E : MachC.sub X a l = MachC.sub c a l).
  { rewrite <- (firstn_skipn (Z.to_nat p) X) at 1. fold c. unfold rin in Hr. apply csub_app; lia. }
  unfold ist_at. rewrite opart_len by (rewrite Nc; exact Hr). split; [exact L1|]. split; [exact L2|].
  unfold opart. rewrite o2b_b2o_map, <- E. apply loadbytes_part; [exact HX|]. unfold rin in *. lia.
Qed.

Lemma table_read m sk tbl ht X p : m |= mb Writable hb ho (cmv (tbl_c bb so sk tbl) ++ ht) ->
  Mem.loadbytes m bb so (nb X) = Some (map Byte X) -> 0 <= p <= nb X -> tbl_in p tbl ->
  let fs := efields (firstn (Z.to_nat p) X) tbl in
  (forall i nm vl, nth_error fs i = Some (nm, vl) -> exists np vp,
     name_at m hb (ho + 32 * Z.of_nat i) bb so np nm /\ ist_at m hb (ho + 32 * Z.of_nat i + 16) bb (so + vp) vl) /\
  Mem.load Mint64 m hb (ho + 32 * Z.of_nat (length fs) + 8) = Some (Vlong Int64.zero) /\
  Mem.load Mint64 m hb (ho + 32 * Z.of_nat (length fs) + 24) = Some (Vlong Int64.zero).
Proof.
  intros H HX Hp (es & q & -> & He) fs. set (c := firstn (Z.to_nat p) X) in *.
  assert (Efs : fs = efields c es) by (unfold fs, efields; rewrite flat_map_app; cbn [flat_map efield]; apply app_nil_r).
  assert (H0 : m |= mb Writable hb ho (cmv (tbl_c bb so sk (es ++ [ETerm q])))).
  { pose proof (mb_sub m Writable hb ho [] _ ht H) as K. cbn [length] in K. rewrite Z.add_0_r in K. exact K. }
  assert (Cut : forall es1 en es2 A1 l1 A2 l2, es ++ [ETerm q] = es1 ++ en :: es2 ->
    (exists pb1 po1 pb2 po2, ent_c bb so sk en = [(Mptr, Vptr pb1 (Ptrofs.repr po1)); (Mint64, Vlong (Int64.repr l1)); (Mptr, Vptr pb2 (Ptrofs.repr po2)); (Mint64, Vlong (Int64.repr l2))] /\
       A1 = Vptr pb1 (Ptrofs.repr po1) /\ A2 = Vptr pb2 (Ptrofs.repr po2)) ->
    let o := ho + 32 * Z.of_nat (length es1) in
    Mem.load Mptr m hb o = Some A1 /\ Mem.load Mint64 m hb (o + 8) = Some (Vlong (Int64.repr l1)) /\
    Mem.load Mptr m hb (o + 16) = Some A2 /\ Mem.load Mint64 m hb (o + 16 + 8) = Some (Vlong (Int64.repr l2))).
  { intros es1 en es2 A1 l1 A2 l2 E (pb1 & po1 & pb2 & po2 & Ee & -> & ->) o. rewrite E in H0.
    assert (Et : tbl_c bb so sk (es1 ++ en :: es2) = tbl_c bb so sk es1 ++ ent_c bb so sk en ++ tbl_c bb so sk es2)
      by (unfold tbl_c; rewrite flat_map_app; reflexivity).
    rewrite Et, Ee in H0. pose proof (tbl_len sk es1) as Lt.
    assert (D : (8 | ho + 32 * Z.of_nat (length es1))) by (apply Z.divide_add_r; [exact Hho|exists (4 * Z.of_nat (length es1)); lia]).
    pose proof (ist_cells m Writable hb ho (tbl_c bb so sk es1) pb1 po1 l1 ((Mptr, Vptr pb2 (Ptrofs.repr po2)) :: (Mint64, Vlong (Int64.repr l2)) :: tbl_c bb so sk es2) H0) as K1.
    assert (Ea : tbl_c bb so sk es1 ++ [(Mptr, Vptr pb1 (Ptrofs.repr po1)); (Mint64, Vlong (Int64.repr l1)); (Mptr, Vptr pb2 (Ptrofs.repr po2)); (Mint64, Vlong (Int64.repr l2))] ++ tbl_c bb so sk es2 =
      (tbl_c bb so sk es1 ++ [(Mptr, Vptr pb1 (Ptrofs.repr po1)); (Mint64, Vlong (Int64.repr l1))]) ++ [(Mptr, Vptr pb2 (Ptrofs.repr po2)); (Mint64, Vlong (Int64.repr l2))] ++ tbl_c bb so sk es2)
      by (rewrite <- app_assoc; reflexivity).
    pose proof (ist_cells m Writable hb ho _ pb2 po2 l2 _ (eq_ind _ (fun z => m |= mb Writable hb ho (cmv z)) H0 _ Ea)) as K2.
    assert (L2 : Z.of_nat (length (cmv (tbl_c bb so sk es1 ++ [(Mptr, Vptr pb1 (Ptrofs.repr po1)); (Mint64, Vlong (Int64.repr l1))]))) = 32 * Z.of_nat (length es1) + 16).
    { rewrite cmv_app, length_app, Lt. change (length (cmv [(Mptr, Vptr pb1 (Ptrofs.repr po1)); (Mint64, Vlong (Int64.repr l1))])) with 16%nat. lia. }
    replace (Z.of_nat (length (cmv (tbl_c bb so sk es1)))) with (32 * Z.of_nat (length es1)) in K1 by lia. rewrite L2 in K2.
    destruct (K1 D) as (? & ?). replace (ho + (32 * Z.of_nat (length es1) + 16)) with (o + 16) in K2 by (unfold o; lia).
    destruct K2 as (? & ?); [apply Z.divide_add_r; [exact D|exists 2; reflexivity]|]. auto. }
  rewrite Efs. split; [|rewrite (efields_len _ _ _ He)].
  - intros i nm vl Hi. destruct (efields_nth _ _ _ He _ _ Hi) as (en & Hn & Hin & Ef).
    destruct (nth_error_split _ _ Hn) as (es1 & es2 & -> & <-). rewrite <- app_assoc in Cut. cbn [app] in Cut.
    destruct en as [[[[np nl] vp] vl0]|vp vl0|]; [| |contradiction]; cbn [efield] in Ef; injection Ef as <- <-; cbn [ent_in] in Hin.
    + destruct Hin as (R1 & R2). destruct (Cut _ _ _ _ nl _ vl0 eq_refl ltac:(do 4 eexists; split; [reflexivity|split; reflexivity])) as (L1 & L2 & L3 & L4).
      exists np, vp. split; [apply NmBuf|]; apply part_at; assumption.
    + destruct (Cut _ _ _ _ 4 _ vl0 eq_refl ltac:(do 4 eexists; split; [reflexivity|split; reflexivity])) as (L1 & L2 & L3 & L4).
      exists 0, vp. split; [apply NmHost; [reflexivity|exact L1|exact L2]|]. apply part_at; assumption.
  - destruct (Cut es (ETerm q) [] _ 0 _ 0 eq_refl ltac:(do 4 eexists; split; [reflexivity|split; reflexivity])) as (_ & L2 & _ & L4).
    split; [exact L2|]. replace (ho + 32 * Z.of_nat (length es) + 24) with (ho + 32 * Z.of_nat (length es) + 16 + 8) by lia. exact L4.
Qed.

(** The start line in [sl], if the caller gave one. *)
Lemma line_read m b o l X p : m |= mb Writable b o (cmv (RqBase.slc bb so l)) -> (8 | o) ->
  Mem.loadbytes m bb so (nb X) = Some (map Byte X) -> 0 <= p <= nb X ->
  rin p (mp l) (ml l) -> rin p (up l) (ul l) -> rin p (vp l) (vl l) ->
  let ln := eline (firstn (Z.to_nat p) X) l in
  ist_at m b o bb (so + mp l) (hl_m ln) /\ ist_at m b (o + 16) bb (so + up l) (hl_u ln) /\ ist_at m b (o + 32) bb (so + vp l) (hl_v ln).
Proof.
  intros H A HX Hp R1 R2 R3 ln. set (M := methc (meth l)).
  assert (D : forall k, (8 | o + 16 * k)) by (intros k; apply Z.divide_add_r; [exact A|exists (2 * k); lia]).
  destruct (ist_cells m Writable b o [] bb (so + mp l) (ml l) (ist_v bb so (up l) (ul l) ++ ist_v bb so (vp l) (vl l) ++ M) H (D 0)) as (A1 & A2).
  destruct (ist_cells m Writable b o (ist_v bb so (mp l) (ml l)) bb (so + up l) (ul l) (ist_v bb so (vp l) (vl l) ++ M) H (D 1)) as (B1 & B2).
  destruct (ist_cells m Writable b o (ist_v bb so (mp l) (ml l) ++ ist_v bb so (up l) (ul l)) bb (so + vp l) (vl l) M H (D 2)) as (C1 & C2).
  change (Z.of_nat (length (cmv []))) with 0 in A1, A2. rewrite Z.add_0_r in A1, A2.
  change (Z.of_nat (length (cmv (ist_v bb so (mp l) (ml l))))) with 16 in B1, B2.
  change (Z.of_nat (length (cmv (ist_v bb so (mp l) (ml l) ++ ist_v bb so (up l) (ul l))))) with 32 in C1, C2.
  split; [|split]; apply part_at; assumption.
Qed.

(** What the C memory holds after a header section [HrDone n _ _ _ ln fs]:
    in the header table entry [i] is the [i]-th field and an entry of two
    empty strings ends it; in [sl], if there is one, the start line.
    Without one ([slp = None]) nothing is said of the start line. *)
Definition head_mem (m : mem) (ln : hline) (fs : list hfield) : Prop :=
  (forall i nm vl, nth_error fs i = Some (nm, vl) -> exists np vp,
     name_at m hb (ho + 32 * Z.of_nat i) bb so np nm /\ ist_at m hb (ho + 32 * Z.of_nat i + 16) bb (so + vp) vl) /\
  (Mem.load Mint64 m hb (ho + 32 * Z.of_nat (length fs) + 8) = Some (Vlong Int64.zero) /\
   Mem.load Mint64 m hb (ho + 32 * Z.of_nat (length fs) + 24) = Some (Vlong Int64.zero)) /\
  match slp with
  | None => True
  | Some (b, o) => exists a1 a2 a3, ist_at m b o bb (so + a1) (hl_m ln) /\ ist_at m b (o + 16) bb (so + a2) (hl_u ln) /\ ist_at m b (o + 32) bb (so + a3) (hl_v ln)
  end.

Theorem fields_read g x n1 n2 st p fl cl bl k tbl l S : mcfg_ok g -> 0 < nb x -> match slp with None => True | Some (_, o) => (8 | o) end ->
  HW g x n1 n2 = FDone st p fl cl bl k tbl l -> FPOST (WBUF g x n1 n2) (HW g x n1 n2) S ->
  let c := firstn (Z.to_nat p) (WBUF g x n1 n2) in
  exists m', S = Returnstate (Vint (Int.repr p)) kc m' /\
    Mem.loadbytes m' bb so (nb x) = Some (map Byte (WBUF g x n1 n2)) /\ head_mem m' (eline c l) (efields c tbl).
Proof.
  intros OK Hx Hal E HP c. pose proof (WBUF_len g OK x n1 n2 Hx) as Lw. set (X := WBUF g x n1 n2) in *.
  destruct (HW_table g OK _ _ _ _ _ _ _ _ _ _ _ Hx E) as (Ht & R1 & R2 & R3).
  pose proof (HW_good g OK x n1 n2 Hx) as G. rewrite E in G, HP. destruct G as (Gp & _).
  assert (Nx : nb X = nb x) by (unfold nb; lia).
  assert (Xne : X <> []) by (intros Q; rewrite Q in Nx; unfold nb in *; cbn in Nx; lia).
  destruct (fpost_buffer X (FDone st p fl cl bl k tbl l) S Xne ltac:(discriminate) HP) as (v0 & m0' & E0 & HX).
  unfold H1Main.FPOST in HP. destruct HP as (R & ht & Hi & m' & -> & R' & Hm & _ & Hsl & Hk). injection E0 as _ <-.
  exists m'. split; [reflexivity|]. rewrite <- Nx. split; [exact HX|].
  assert (Hin : In (mb Writable hb ho (cmv (tbl_c bb so k tbl) ++ ht)) R').
  { apply Hk; [left; reflexivity|]. intros id ty L Hty. apply (not_local _ _ _ _ Hhb) with (ty := ty); [|exact Hty].
    rewrite length_app, tbl_len. destruct Ht as (es & q & -> & _). rewrite length_app. cbn [length]. lia. }
  destruct (table_read m' k tbl ht X p (In_seps _ _ _ (minv_seps _ _ _ _ Hm) Hin) HX ltac:(lia) Ht) as (T1 & T2).
  split; [exact T1|]. split; [exact T2|]. destruct slp as [[b o]|]; [|exact I].
  exists (mp l), (up l), (vp l). apply line_read; try assumption; [|lia]. apply (In_seps _ _ _ (minv_seps _ _ _ _ Hm)). apply Hsl. left. reflexivity.
Qed.

(** IV125: what [MachStage.body_head] says of the C code, with the fields.
    From a state whose return is described by [FPOST] for a run on [ox],
    the code reaches a return after which the buffer holds [X] and, when
    the stage's result is [HrDone], the memory holds its start line and its
    fields. *)
Theorem body_fields g P ox S0 : mcfg_ok g -> ox <> [] -> match slp with None => True | Some (_, o) => (8 | o) end ->
  (exists f X r, (exists n1 n2, f = HW g (map o2b ox) n1 n2 /\ X = WBUF g (map o2b ox) n1 n2) /\ proj_head P X f = Some r /\ mach_head g P ox r /\
     length X = length ox /\ reaches S0 (FPOST X f)) ->
  exists r X, mach_head g P ox r /\ length X = length ox /\
    reaches S0 (fun S => exists v m', S = Returnstate v kc m' /\ Mem.loadbytes m' bb so (nb X) = Some (map Byte X) /\
      match r with HrDone n _ _ _ ln fs => v = Vint (Int.repr (Z.of_nat n)) /\ head_mem m' ln fs | _ => True end).
Proof.
  intros OK Hox Hal (f & X & r & (n1 & n2 & Ef & EX) & Hr & Hh & Lx & HR). exists r, X. split; [exact Hh|]. split; [exact Lx|].
  assert (Hx : 0 < nb (map o2b ox)) by (rewrite nb_map; destruct ox; [congruence|cbn [length]; lia]).
  assert (Nx : nb X = nb (map o2b ox)) by (rewrite nb_map; unfold nb; lia).
  assert (Xne : X <> []) by (intros Q; rewrite Q in Nx; unfold nb in *; cbn in Nx; lia).
  eapply reaches_mono; [exact HR|]. intros S HP.
  assert (Alt : (exists v m', S = Returnstate v kc m' /\ Mem.loadbytes m' bb so (nb X) = Some (map Byte X))).
  { apply (fpost_buffer X f S Xne); [|exact HP]. intros ->. discriminate Hr. }
  destruct f as [rv w p fl cl bl [|] l|w p fl cl bl k tbl l|]; [| | |discriminate Hr]; cbn [proj_head] in Hr.
  1, 2: injection Hr as <-; destruct Alt as (v & m' & A & B); exists v, m'; auto.
  clear Alt. pose proof (HW_good g OK (map o2b ox) n1 n2 Hx) as G. rewrite <- Ef in G. destruct G as (Gp & _). subst X.
  destruct (fields_read g (map o2b ox) n1 n2 w p fl cl bl k tbl l S OK Hx Hal (eq_sym Ef) ltac:(rewrite <- Ef; exact HP)) as (m' & A & B & C).
  exists (Vint (Int.repr p)), m'. split; [exact A|]. rewrite Nx. split; [exact B|].
  destruct (p_head P _ _ _ _) in Hr; injection Hr as <-; [| |exact I]; (split; [rewrite Z2Nat.id by lia; reflexivity|exact C]).
Qed.
End READ.

(** ** IV-F39: the two theorems put together

    What the C code gives at the return of a first call on a request, from
    [http_msg_rqbefore] and under the premises of [MachStage.body_head].
    What is said depends on the exit and on the caller:
    - every return: the buffer holds [X];
    - [HrDone]: the return value is the consumed length and [hdr[]] is the
      table of the fields; an entry whose name is the constant "host" is
      [NmHost], of which the pointer and the length are said, not that the
      constant's block holds these octets;
    - [HrDone], and the caller gave a start line ([slp = Some _], which
      h1_parse_msg_hdrs does for a request): its three parts.  With
      [slp = None], [head_mem] says nothing of the start line. *)
Section EXPORT.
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
Hypothesis Hbb : Mem.valid_block m0 bb.

Theorem head_return k le m :
  call_cont k = kc ->
  RqBase.REL bf m0 fpw (RQO bf hb ho ht0 c yc (slpR slp csl ++ Rc)) bb so x pbuf (Vptr hb (Ptrofs.repr ho)) (vslp_of slp) hnum bm om
    Int.zero h_next h_ec h_es Int64.zero Int64.zero RULES (rq0 (m_fl g) (m_fo g) (m_fx g)) le m ->
  exists r X, mach_head g P ox r /\ length X = length ox /\
    reaches (State fmain (Sgoto (lbl_id RqBefore)) k (env_of bf) le m)
      (fun S => exists v m', S = Returnstate v kc m' /\ Mem.loadbytes m' bb so (nb X) = Some (map Byte X) /\
        match r with HrDone n _ _ _ ln fs => v = Vint (Int.repr (Z.of_nat n)) /\ head_mem bb so slp hb ho m' ln fs | _ => True end).
Proof.
  intros Hk HR. apply (body_fields kc bf m0 fpw bb so pbuf slp Rc bm om h_ec h_es hb ho Hbb Hhb Hho Hfr g P ox _ OK Hx0).
  - destruct slp as [[b o]|]; [|exact I]. exact (proj1 (proj2 (proj2 Hslp))).
  - eapply (body_head g P OK kc bf m0 fpw bb so ox pbuf slp csl Rc bm om h_next h_ec h_es hb ho ht0 c yc); eassumption.
Qed.
End EXPORT.
