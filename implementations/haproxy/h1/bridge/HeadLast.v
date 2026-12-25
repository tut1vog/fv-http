(** * The last line of a section, and a finished run *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders HapReq.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Glob Callee Mach MachH MachC HdRunM HdRun UriM MachL MachExt MachSim MachStage.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
From FvH1B Require Import HeadBase HeadHd HeadUri.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The run over the lines *)
Section RUN.
Variables (cb : bool * bool) (X0 X1 : bytes) (hnum : int) (cc : ccs) (sk B0 : Z).
Hypothesis Hsk : 0 <= sk.
Hypothesis Hwf : ccs_wf cc.
Hypothesis Hln : ccs_len cc.
Hypothesis RD : CcRead cc.
Hypothesis Hm : Z.of_nat (length X0) <= Int.max_signed.
Hypothesis HB0 : 0 <= B0.

(** What lies before the first header line is not written. *)
Definition BI (L : hlbl) (Y : bytes) (s : hs) : Prop := firstn (Z.to_nat B0) Y = firstn (Z.to_nat B0) X0 /\
  match L with HdrFirst' => B0 <= hpi s | HOod | HInvalid | HFull | HUnsup => True | _ => B0 <= sk + hsol s end.
Definition RInv (L : hlbl) (Z : list byte) (s : hs) : Prop := exists Y, Z = o2bs Y /\ length Y = length X0 /\ HI cb X1 sk L Y s /\ BI L Y s.

Lemma hstep_bi L Y s x : hlab L = true -> BI L Y s -> let r := MachH.hstep x sk RULES Int.zero L s in BI (fst r) Y (snd r).
Proof.
  intros HL (E & H). cbv zeta. split; [exact E|]. destruct L; try discriminate HL; cbv [MachH.hstep hval2 heat hharden]; cbv zeta; cases_if;
    cbn [fst snd hpi hsol hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd]; try exact I; lia.
Qed.
Lemma hrun_ri n : forall L Z s, RInv L Z s -> let '(L', s', Z') := hrun hnum Int.zero RULES sk cc n L Z s in RInv L' Z' s'.
Proof.
  induction n as [|n IH]; intros L Z s H; [exact H|]. cbn [hrun]. destruct (hlab L) eqn:HL.
  - destruct H as (Y & -> & Ly & A & B). pose proof (hstep_hi cb X1 sk Hsk L s Y HL A) as A'. pose proof (hstep_bi L Y s (o2bs Y) HL B) as B'. cbv zeta in A', B'.
    destruct (MachH.hstep _ _ _ _ L s) as [L' s']. apply IH. exists Y. auto.
  - destruct L; try exact H. destruct H as (Y & -> & Ly & A & B). pose proof (hcomplete_hi cb X1 hnum cc sk Hsk Hwf Hln RD Y s ltac:(rewrite Ly; exact Hm) A) as K.
    destruct (hcomplete _ _ _ _ _ _ _) as [[L' s'] Z']. apply IH. destruct K as (Y' & -> & Ly' & A' & F & S). exists Y'. split; [reflexivity|]. split; [congruence|]. split; [exact A'|].
    destruct B as (B1 & B2). split.
    + assert (Q : forall (V W : bytes), firstn (Z.to_nat (sk + hsol s)) V = firstn (Z.to_nat (sk + hsol s)) W -> firstn (Z.to_nat B0) V = firstn (Z.to_nat B0) W).
      { intros V W E. apply (f_equal (firstn (Z.to_nat B0))) in E. rewrite !firstn_firstn in E. replace (Nat.min _ _) with (Z.to_nat B0) in E by lia. exact E. }
      rewrite (Q _ _ F). exact B1.
    + destruct L'; try exact I; destruct S as [S|[N S]]; try discriminate S; try (contradiction N; reflexivity); lia.
Qed.
End RUN.

(** ** Methods *)
Definition mcode (m : HapReq.meth) : Z :=
  match m with MGet => 1 | MPut => 4 | MHead => 2 | HapReq.MPost => 3 | MTrace => 6 | MDelete => 5 | MConnect => 7 | MOptions => 0 | MOther => 8 end.
Lemma cbeqb_o2bs u v : Callee.beqb (o2bs u) (o2bs v) = bytes_eqb u v.
Proof.
  unfold Callee.beqb. destruct (list_eq_dec _ _ _) as [E|N].
  - apply (f_equal (map b2o)) in E. unfold o2bs in E. rewrite !map_map in E. rewrite !(map_ext _ (fun b => b) b2o_o2b), !map_id in E. subst v. symmetry. apply bytes_eqb_eq. reflexivity.
  - destruct (bytes_eqb u v) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. congruence.
Qed.
Lemma fmeth_code m : fmeth (o2bs m) = mcode (find_meth m).
Proof.
  unfold fmeth, find_meth.
  change m_get with (o2bs (s2b "GET")). change m_put with (o2bs (s2b "PUT")). change m_head with (o2bs (s2b "HEAD")). change m_post with (o2bs (s2b "POST")).
  change m_trace with (o2bs (s2b "TRACE")). change m_delete with (o2bs (s2b "DELETE")). change m_connect with (o2bs (s2b "CONNECT")). change m_options with (o2bs (s2b "OPTIONS")).
  rewrite !cbeqb_o2bs. repeat (destruct (bytes_eqb m _); [reflexivity|]). reflexivity.
Qed.
Lemma not_connect m : m <> s2b "CONNECT" -> find_meth m <> MConnect.
Proof.
  intros N. unfold find_meth. do 6 (match goal with |- context [if ?c then _ else _] => destruct c; [discriminate|] end).
  destruct (bytes_eqb m (s2b "CONNECT")) eqn:E; [apply bytes_eqb_eq in E; contradiction (N E)|]. match goal with |- context [if ?c then _ else _] => destruct c; discriminate end.
Qed.
Lemma u_star c : (Byte.signed (o2b c) =? 42) = byte_eqb c Init.Byte.x2a. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma u_abs c : (Byte.signed (o2b c) =? 47) = byte_eqb c Init.Byte.x2f. Proof. destruct c; vm_compute; reflexivity. Qed.

(** ** The checks *)
(** A Transfer-Encoding in HTTP/1.0 sets the bit of "close" (src/h1.c 1393). *)
Definition closes (b : bool) (e : ix) : ix := set_conn e (ix_clo e || b) (ix_kal e) (ix_upg e).
Lemma closes_no e : closes false e = e.
Proof. destruct e. unfold closes, set_conn. cbn. rewrite orb_false_r. reflexivity. Qed.
Lemma fx_or32 cb f l e : FX cb f l e -> FX cb (Int.or f (Int.repr 32)) l (closes true e).
Proof.
  intros [[A A'] B C D E F G H I J K Oc Ok]. constructor; cbn [closes set_conn ix_te ix_tec ix_chnk ix_teo ix_clen ix_upg ix_upghdr ix_ws ix_resp ix_clo ix_kal]; rewrite ?iand_or_ne by reflexivity; auto.
  rewrite !orb_true_r. change 32 with (2 ^ 5). rewrite iand_bit, Int.bits_or, Int.testbit_repr, Z.pow2_bits_true by (change Int.zwordsize with 32; lia). apply orb_true_r.
Qed.
Lemma ltail_ok cb s tbl e st s' tbl' : FX cb (hflags s) (hcl s) e -> ltail RULES s tbl = LDone st s' tbl' ->
  tbl' = tbl /\ hpi s' = hpi s /\ FX cb (hflags s') (hcl s') (closes (ix_te e && negb (iand (hflags s) 16)) e) /\ iand (hflags s') 16 = iand (hflags s) 16 /\
  (if ix_te e then ix_clen e = None /\ ix_chnk e = true /\ st = 26 else st = 27).
Proof.
  intros F. unfold ltail. rewrite (fx_te _ _ _ _ F), (fx_cl _ _ _ _ F). destruct (ix_te e).
  - destruct (ix_clen e); [destruct (hharden _ _ _) as [? []]; discriminate|]. set (f := if iand (hflags s) 16 then _ else _).
    assert (Ff : FX cb f (hcl s) (closes (negb (iand (hflags s) 16)) e) /\ iand f 16 = iand (hflags s) 16) by (unfold f; destruct (iand (hflags s) 16) eqn:E; cbn [negb]; [rewrite closes_no; auto|split; [apply fx_or32; exact F|rewrite iand_or_ne by reflexivity; exact E]]).
    destruct Ff as (Ff & Fv). rewrite (fx_chnk _ _ _ _ Ff). cbn [closes set_conn ix_chnk andb]. destruct (ix_chnk e); [|discriminate]. intros H. injection H as <- <- <-. cbn [hset_fl hpi hflags hcl]. auto 10.
  - cbn [andb]. rewrite closes_no. intros H. injection H as <- <- <-. auto 10.
Qed.

Section LAST.
Variables (cb : bool * bool) (Y : bytes) (sk : Z) (cc : ccs) (hnum : int).
Hypothesis RD : CcRead cc.
Hypothesis Hm : Z.of_nat (length Y) <= Int.max_signed.
Local Notation x := (o2bs Y).
Local Notation seg := (seg Y).

Lemma opart_seg p a l : 0 <= a -> 0 <= l -> a + l <= p -> opart (firstn (Z.to_nat p) x) a l = seg a (a + l).
Proof.
  intros H1 H2 H3. unfold opart, MachC.sub, HeadBase.seg, o2bs. rewrite firstn_map, skipn_map, firstn_map, map_map, (map_ext _ (fun b => b) b2o_o2b), map_id.
  rewrite skipn_firstn_comm, firstn_firstn. f_equal. lia.
Qed.
Lemma efields_buf p l acc : Forall (entin p) l -> map (entf Y) l = acc -> efields (firstn (Z.to_nat p) x) (map EBuf l) = acc.
Proof.
  intros H <-. unfold efields. induction H as [|[[[np nl] vp] vl] l H _ IH]; [reflexivity|]. cbn [map flat_map efield app entf]. rewrite IH. unfold entin, inb in H. rewrite !opart_seg by lia. reflexivity.
Qed.
Lemma seg_isnil a l : 0 <= a -> 0 <= l -> a + l <= nb x -> is_nil (seg a (a + l)) = (l =? 0).
Proof.
  intros H1 H2 H3. pose proof (seg_len Y a (a + l) ltac:(lia) H3) as L. destruct (HeadBase.seg Y a (a + l)); cbn [length] in L; cbn [is_nil]; symmetry; [apply Z.eqb_eq|apply Z.eqb_neq]; lia.
Qed.
Lemma efields_app c a b : efields c (a ++ b) = efields c a ++ efields c b. Proof. apply flat_map_app. Qed.

Lemma lstep_ok s e acc l M st s' tbl : Cm cb Y (sk + hsol s) s e acc -> 0 <= hpi s < nb x -> sk + hsol s <= hpi s ->
  0 <= up l -> 0 <= ul l -> up l + ul l <= sk + hsol s -> meth l = Some (fmeth (o2bs M)) -> M <> s2b "CONNECT" ->
  lstep cc RULES hnum l x s = LDone st s' tbl ->
  exists y addh, Cur Y (hpi s) LF y /\ hpi s' = hpi s + 1 /\ uri_check (find_meth M) (seg (up l) (up l + ul l)) (ix_host e) = Some addh /\
    efields (firstn (Z.to_nat (hpi s + 1)) x) tbl = rev acc ++ addh /\ FX cb (hflags s') (hcl s') (closes (ix_te e && negb (iand (hflags s) 16)) e) /\ iand (hflags s') 16 = iand (hflags s) 16 /\
    (if ix_te e then ix_clen e = None /\ ix_chnk e = true /\ st = 26 else st = 27).
Proof.
  intros C Hi Hs U1 U2 U3 Mt NC. pose proof (not_connect M NC) as NC'. unfold lstep. cbv zeta.
  assert (Sg : forall i c y, Cur Y i c y -> Byte.signed (nth (Z.to_nat i) x Byte.zero) = Byte.signed (o2b c)) by (intros i c y Hc; exact (cur_sgn Y i c y Hc)).
  destruct (cur_ex Y _ Hi) as (c0 & y0 & C0). rewrite (Sg _ _ _ C0). destruct (Byte.signed (o2b c0) =? 10) eqn:E0; cbn [negb]; [|discriminate]. apply (h_eq c0 LF) in E0. subst c0.
  destruct (_ <=? _); [discriminate|]. pose proof (cm_fx _ _ _ _ _ _ C) as F.
  cbn [hset_pi hflags hhc hidx hl hsol]. destruct (iand (hflags s) 2052); [discriminate|]. rewrite Mt, fmeth_code.
  set (u := up l) in *. set (n := ul l) in *. destruct (n =? 0) eqn:En; [discriminate|]. apply Z.eqb_neq in En.
  assert (Hn : u + n <= nb x) by lia. destruct (cur_ex Y u ltac:(lia)) as (c & y & Cu). rewrite !(Sg _ _ _ Cu), u_star, u_abs.
  assert (Eu : seg u (u + n) = c :: seg (u + 1) (u + n)) by (apply (seg_cons Y u (u + n) c y Cu); lia).
  assert (Tb : forall add, efields (firstn (Z.to_nat (hpi s + 1)) x) (map EBuf (hl s) ++ add) = rev acc ++ efields (firstn (Z.to_nat (hpi s + 1)) x) add).
  { intros add. rewrite efields_app. f_equal. apply efields_buf; [|exact (cm_ac _ _ _ _ _ _ C)]. eapply Forall_impl; [|exact (cm_in _ _ _ _ _ _ C)]. intros h H. refine (entin_mono _ _ _ H _). lia. }
  assert (Fin : forall s1 add addh, hpi s1 = hpi s + 1 -> hflags s1 = hflags s -> hcl s1 = hcl s -> ltail RULES s1 (map EBuf (hl s) ++ add) = LDone st s' tbl ->
     efields (firstn (Z.to_nat (hpi s + 1)) x) add = addh -> uri_check (find_meth M) (seg u (u + n)) (ix_host e) = Some addh ->
     exists y addh, Cur Y (hpi s) LF y /\ hpi s' = hpi s + 1 /\ uri_check (find_meth M) (seg u (u + n)) (ix_host e) = Some addh /\
       efields (firstn (Z.to_nat (hpi s + 1)) x) tbl = rev acc ++ addh /\ FX cb (hflags s') (hcl s') (closes (ix_te e && negb (iand (hflags s) 16)) e) /\ iand (hflags s') 16 = iand (hflags s) 16 /\
       (if ix_te e then ix_clen e = None /\ ix_chnk e = true /\ st = 26 else st = 27)).
  { intros s1 add addh P1 P2 P3 T A Uc. rewrite <- P2, <- P3 in F. destruct (ltail_ok _ _ _ _ _ _ _ F T) as (-> & T1 & T2 & T3 & T4). exists y0, addh. split; [exact C0|]. split; [congruence|]. split; [exact Uc|].
    split; [rewrite Tb, A; reflexivity|]. split; [rewrite <- P2; exact T2|]. split; [congruence|exact T4]. }
  destruct (byte_eqb c Init.Byte.x2a) eqn:E1.
  { destruct (_ || _) eqn:E2; [discriminate|]. apply orb_false_iff in E2. destruct E2 as [E2 E3]. apply negb_false_iff in E2, E3. apply Z.eqb_eq in E3.
    intros H. refine (Fin _ [ETerm _] [] _ _ _ H _ _); try reflexivity. rewrite Eu. cbn [uri_check]. rewrite E1, E3, seg_nil. destruct (find_meth M); try discriminate E2; reflexivity. }
  destruct (byte_eqb c Init.Byte.x2f) eqn:E2.
  { destruct (_ =? 7); [discriminate|]. intros H. refine (Fin _ [ETerm _] [] _ _ _ H _ _); try reflexivity. rewrite Eu. cbn [uri_check]. rewrite E1, E2. destruct (find_meth M); try reflexivity. contradiction NC'. reflexivity. }
  assert (Ic : is_connect (find_meth M) = false) by (destruct (find_meth M); try reflexivity; contradiction NC'; reflexivity).
  assert (M7 : (mcode (find_meth M) =? 7) = false) by (destruct (find_meth M); try reflexivity; discriminate Ic). rewrite !M7. cbn [negb].
  pose proof (scheme_ok Y u n U1 ltac:(lia) Hn) as Sc. destruct (scheme_m x u n) as [[sa k]|].
  2: { destruct (auth_m x u n) as [aa al]. destruct (auth_c _ _); discriminate. }
  destruct Sc as (-> & Hk & Ps). pose proof (auth_ok Y (u + k) (n - k) ltac:(lia) ltac:(lia) ltac:(lia)) as Au. destruct (auth_m x (u + k) (n - k)) as [aa al]. destruct Au as (A1 & A2 & A3 & A4).
  replace (u + k + (n - k)) with (u + n) in A3, A4 by lia. unfold lsub. rewrite !(csub_seg Y) by lia.
  destruct (auth_c cc _) eqn:Ea; [discriminate|].
  assert (Fb : auth_forbidden (seg aa (aa + al)) = false).
  { apply (rd_auth _ RD); [|exact Ea]. unfold short. rewrite (seg_len Y) by lia. rewrite nb_x in Hn. lia. }
  change UriM.s_https with (o2bs s_https_sch). change UriM.s_http with (o2bs s_http_sch). rewrite !ieqb_o2bs.
  pose proof (port_ok Y aa al ltac:(lia) A2 ltac:(lia)) as Po.
  assert (Uh : (match port_m x aa al with Some (_, pl) => al - (pl + 1) | None => al end =? 0) = is_nil (host_part (seg aa (aa + al)))).
  { destruct (port_m x aa al) as [[pa pl]|]; [destruct Po as (P1 & P2 & P3 & _ & ->)|destruct Po as (_ & ->)].
    - symmetry. apply seg_isnil; lia.
    - symmetry. apply seg_isnil; lia. }
  rewrite Uh. destruct (is_nil _ && _) eqn:Es; [discriminate|].
  assert (Uc : uri_check (find_meth M) (seg u (u + n)) (ix_host e) =
     if match ix_host e with Some h => ieq2 (seg aa (aa + al)) h || mismatch_ok (seg u (u + k)) (seg aa (aa + al)) h | None => true end
     then match ix_host e with Some _ => Some [] | None => if is_nil (seg aa (aa + al)) then Some [] else
        Some [(FvHttp.Grammar.s_host, match host_port (seg aa (aa + al)) with Some p => if default_port (Some (seg u (u + k))) p then host_part (seg aa (aa + al)) else seg aa (aa + al) | None => seg aa (aa + al) end)] end
     else None).
  { rewrite Eu. cbn [uri_check]. rewrite E1, E2. rewrite <- Eu, Ps, A4, Fb, Ic. cbn [negb andb]. rewrite Es. cbn [negb andb option_map fst]. destruct (match ix_host e with Some h => _ | None => true end); reflexivity. }
  pose proof (cm_h _ _ _ _ _ _ C) as Ho. unfold hostr in Ho. unfold host_of. cbn [hidx hl hset_pi].
  destruct (ix_host e) as [h|].
  - destruct Ho as (H0 & np & nl & vp & vl & N & S). destruct (hidx s =? -1) eqn:Ei; [apply Z.eqb_eq in Ei; lia|].
    match goal with |- context [nth ?a ?l ?d] => replace (nth a l d) with (np, nl, vp, vl) by (symmetry; exact (nth_error_nth _ _ d N)) end.
    pose proof (cm_in _ _ _ _ _ _ C) as Fi. rewrite Forall_forall in Fi. pose proof (Fi _ (nth_error_In _ _ N)) as I. unfold entin, inb in I.
    rewrite (csub_seg Y vp vl) by lia. rewrite S, ieqb_o2bs. rewrite (vmis_ok Y u k aa al vp vl) by lia. rewrite S.
    destruct (ieq2 _ h || mismatch_ok _ _ h) eqn:Eo.
    + replace (if ieq2 _ h then 0 else _) with 0 by (destruct (ieq2 _ h); [reflexivity|]; cbn [orb] in Eo; rewrite Eo; reflexivity).
      change (0 <? 0) with false. cbv iota. unfold ladd. cbn [hidx hset_pi]. rewrite Ei, andb_false_r. cbn [andb]. intros H. refine (Fin _ [ETerm _] [] _ _ _ H _ Uc); reflexivity.
    + apply orb_false_iff in Eo. destruct Eo as [-> ->]. discriminate.
  - rewrite Ho. change (-1 =? -1) with true. cbv iota. change (0 <? 0) with false. cbv iota. unfold ladd. cbn [hidx hset_pi]. rewrite Ho. change (0 =? 0) with true. change (-1 =? -1) with true. cbn [andb].
    assert (Nl : is_nil (seg aa (aa + al)) = (al =? 0)) by (apply seg_isnil; lia).
    rewrite Nl in Uc. destruct (al =? 0) eqn:El; cbn [negb]; [intros H; refine (Fin _ [ETerm _] [] _ _ _ H _ Uc); reflexivity|].
    destruct (_ <=? _); [discriminate|]. intros H. refine (Fin _ [EHost aa _; ETerm _] _ _ _ _ H _ Uc); [reflexivity..|]. clear H.
    unfold efields. cbn [flat_map efield app]. assert (Hh : map b2o MachC.s_host = FvHttp.Grammar.s_host) by (vm_compute; reflexivity). rewrite Hh. clear Hh. f_equal. f_equal. unfold sch_bytes. rewrite (usub_seg Y u k) by lia.
    destruct (port_m x aa al) as [[pa pl]|]; [destruct Po as (P1 & P2 & P3 & P4 & P5)|destruct Po as (P4 & P5)]; rewrite P4.
    + rewrite (defport_ok Y) by lia. destruct (default_port _ _); rewrite opart_seg by lia; [rewrite P5|]; reflexivity.
    + rewrite opart_seg by lia. reflexivity.
Qed.
End LAST.
