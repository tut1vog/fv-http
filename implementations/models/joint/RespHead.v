(** * DELTA17, DELTA18: the head of a response, as the origin writes it and
    as the proxy reads it

    The text of a response of [NgxOrigin] ([resp_text]) under the parsers of
    [NgxProxy] ([read_head]), which are the specifications that are proved of
    the C functions.

    - [head_more]: what the parsers find does not change when more octets
      come;
    - [head_read]: at the text of a response, with anything behind it, they
      find its code, its fields and the end of its head;
    - [head_len]: and the length of its body, by the Content-Length.
    A statement on two functions; no run and no connection is here.
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvHttp Require NgxLength NgxReqLine NgxReq NgxFwd.
From FvNgxBridge Require BridgePrh.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxOrigin.
From DMNgxProxy Require Import NgxProxy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition zb (b : byte) : Z := Z.of_nat (Byte.to_nat b).
Definition zlen {T : Type} (l : list T) : Z := Z.of_nat (length l).
Lemma octz_app a b : octz (a ++ b) = octz a ++ octz b. Proof. apply map_app. Qed.
Lemma octz_len a : length (octz a) = length a. Proof. apply length_map. Qed.
Lemma zoct_octz x : zoct (octz x) = x.
Proof. unfold zoct, octz. rewrite map_map. rewrite <- (map_id x) at 2. apply map_ext. intros b. destruct b; reflexivity. Qed.
Lemma octz_inj a b : octz a = octz b -> a = b. Proof. intros E. rewrite <- (zoct_octz a), E. apply zoct_octz. Qed.

(** ** More octets change nothing *)
Definition within_z (k : Z) (o : option Z) : Prop := match o with Some z => 0 <= z <= k | None => True end.
Record Ptr (k : Z) (m : HL.pm) : Prop := mkPtr { p_ns : within_z k (HL.hns m); p_ne : within_z k (HL.hne m); p_vs : within_z k (HL.hvs m); p_ve : within_z k (HL.hve m) }.
Lemma within_more k o : within_z k o -> within_z (k + 1) o. Proof. destruct o; cbn; lia. Qed.
Lemma ptr_step s k c m : 0 <= k -> Ptr k m -> match HL.step true true s k c m with HL.RCont m' => Ptr (k + 1) m' | HL.RDone m' | HL.RHDone m' => Ptr k m' | HL.RInval _ => True end.
Proof.
  intros K [A B C D]. pose proof (within_more _ _ A). pose proof (within_more _ _ B). pose proof (within_more _ _ C). pose proof (within_more _ _ D). unfold HL.step. destruct (HL.st m);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; try exact Logic.I; split; cbn; auto; lia.
Qed.
Lemma slice_more x y a n : 0 <= a -> a + n <= zlen x -> HL.slice (x ++ y) a n = HL.slice x a n.
Proof.
  intros A L. unfold HL.slice, zlen in *. destruct (Z.le_gt_cases n 0) as [N|N]; [replace (Z.to_nat n) with 0%nat by lia; reflexivity|].
  rewrite skipn_app, firstn_app, length_skipn. replace (Z.to_nat n - (length x - Z.to_nat a))%nat with 0%nat by lia. cbn [firstn]. apply app_nil_r.
Qed.
Lemma step_more x y k c m : 0 <= k < zlen x -> Ptr k m -> HL.step true true (x ++ y) k c m = HL.step true true x k c m.
Proof.
  intros K [A _ _ _]. assert (E : HL.http_line (x ++ y) k m = HL.http_line x k m).
  { unfold HL.http_line. destruct (HL.hns m) as [h|]; [|reflexivity]. destruct (k - h =? 4) eqn:Q; [|reflexivity]. apply Z.eqb_eq in Q. cbn in A. rewrite slice_more by lia. reflexivity. }
  unfold HL.step. rewrite E. reflexivity.
Qed.
Lemma run_more x y l : forall k m, 0 <= k -> k + zlen l = zlen x -> Ptr k m -> match HL.run true true x k l m with
  | HL.OAgain _ => True | HL.ODone j m' => HL.run true true (x ++ y) k (l ++ y) m = HL.ODone j m' /\ Ptr j m' /\ k <= j < zlen x
  | HL.OHDone j m' => HL.run true true (x ++ y) k (l ++ y) m = HL.OHDone j m' /\ k <= j < zlen x | HL.OInval _ => True end.
Proof.
  unfold zlen. induction l as [|c l IH]; intros k m K L P; [exact Logic.I|]. cbn [HL.run app length] in *. pose proof (ptr_step x k c m K P) as Ps. rewrite step_more by (unfold zlen; try lia; exact P).
  destruct (HL.step true true x k c m) as [m'|m'|m'|m']; try exact Logic.I; [|split; [reflexivity|split; [exact Ps|lia]]|split; [reflexivity|lia]].
  specialize (IH (k + 1) m' ltac:(lia) ltac:(lia) Ps). destruct (HL.run true true x (k + 1) l m'); try exact Logic.I; [destruct IH as (I1 & I2 & I3); split; [exact I1|split; [exact I2|lia]]|destruct IH as (I1 & I3); split; [exact I1|lia]].
Qed.
Lemma ptr_fresh k : Ptr k HL.fresh. Proof. split; exact Logic.I. Qed.
Lemma parse_more x y pos : 0 <= pos -> match HL.parse true true x pos HL.fresh with
  | HL.ODone j m => HL.parse true true (x ++ y) pos HL.fresh = HL.ODone j m /\ Ptr j m /\ pos <= j < zlen x | HL.OHDone j m => HL.parse true true (x ++ y) pos HL.fresh = HL.OHDone j m /\ pos <= j < zlen x | _ => True end.
Proof.
  intros K. unfold HL.parse. destruct (Z.le_gt_cases pos (zlen x)) as [L|L].
  - unfold zlen in *. pose proof (run_more x y (skipn (Z.to_nat pos) x) pos HL.fresh K ltac:(unfold zlen; rewrite length_skipn; lia) (ptr_fresh _)) as R.
    rewrite skipn_app. replace (Z.to_nat pos - length x)%nat with 0%nat by lia. cbn [skipn]. exact R.
  - unfold zlen in *. rewrite skipn_all2 by lia. exact Logic.I.
Qed.
Lemma lines_more x y : forall f f' pos fs gs n, (f <= f')%nat -> 0 <= pos -> read_lines f x pos fs = LAll gs n -> read_lines f' (x ++ y) pos fs = LAll gs n /\ pos <= n <= zlen x.
Proof.
  induction f as [|f IH]; intros f' pos fs gs n Lf K E; [discriminate E|]. destruct f' as [|f']; [lia|]. cbn [read_lines] in *. pose proof (parse_more x y pos K) as P.
  destruct (HL.parse true true x pos HL.fresh) as [m|k m|k m|m]; try discriminate E.
  - destruct P as (-> & [P1 P2 P3 P4] & Pk). destruct (HL.hns m) as [a|]; [|discriminate E]. destruct (HL.hne m) as [e|]; [|discriminate E]. destruct (HL.hvs m) as [v|]; [|discriminate E]. destruct (HL.hve m) as [t|]; [|discriminate E]. cbn in P1, P2, P3, P4.
    rewrite !slice_more by lia. destruct (IH f' (k + 1) _ gs n ltac:(lia) ltac:(lia) E) as (E1 & E2). split; [exact E1|lia].
  - destruct P as (-> & Pk). injection E as <- <-. split; [reflexivity|lia].
Qed.
Definition st_ini : SL.st := SL.St SL.SStart 1 1 0 0 None None None.
Lemma status_more x y p : SL.r_rc (SL.parse x 0 st_ini) = 0 -> SL.r_pos (SL.parse x 0 st_ini) = Some p -> SL.parse (x ++ y) 0 st_ini = SL.parse x 0 st_ini /\ 0 <= p.
Proof.
  unfold SL.parse. cbn [Z.to_nat skipn]. pose proof (SL.run_pos 0 x st_ini) as P. rewrite SL.run_app. destruct (SL.run 0 x st_ini) as [k s|k s|s]; cbn; intros E F; try discriminate E. injection F as <-. split; [reflexivity|lia].
Qed.
(** What the proxy found in the octets that it has is what it would find
    with more of them. *)
Theorem head_more x y h : read_head x = Some h -> read_head (x ++ y) = Some h /\ (uh_len h <= length x)%nat.
Proof.
  unfold read_head. fold st_ini. cbv zeta. destruct (SL.r_rc (SL.parse x 0 st_ini) =? 0) eqn:Rc; [|discriminate]. apply Z.eqb_eq in Rc. pose proof (SL.parse_ptrs x 0 st_ini ltac:(lia) ltac:(cbn; lia)) as Pt.
  destruct (SL.r_pos (SL.parse x 0 st_ini)) as [p|] eqn:Ep; [|discriminate]. destruct (status_more x y p Rc Ep) as (-> & Pp). rewrite Rc, Ep. cbn [Z.eqb]. destruct Pt as (P1 & P2 & _). unfold SL.r_start, SL.r_end in *. destruct (SL.r_version _) as [v|]; [|discriminate].
  destruct (SL.s_start (SL.r_st (SL.parse x 0 st_ini))) as [a|]; [|discriminate]. destruct (SL.s_end (SL.r_st (SL.parse x 0 st_ini))) as [e|]; [|discriminate]. cbn in P1, P2.
  destruct P1 as [P1|(a' & [= <-] & A1 & _)]; [discriminate P1|]. destruct P2 as [P2|(e' & [= <-] & E1)]; [discriminate P2|]. rewrite slice_more by (unfold zlen; lia).
  destruct (read_lines (S (length x)) x p []) as [| |fs n] eqn:El; try discriminate. intros [= <-]. destruct (lines_more x y (S (length x)) (S (length (x ++ y))) p [] fs n ltac:(rewrite length_app; lia) Pp El) as (-> & N). split; [reflexivity|]. unfold zlen in N. cbn. lia.
Qed.

(** ** One field line *)
Definition np (b : byte) : bool := let c := zb b in (32 <? c) && negb (c =? 127) && negb (c =? 58) && negb (c =? 47).
Definition vp (b : byte) : bool := let c := zb b in negb (c =? 0) && negb (c =? 10) && negb (c =? 13).
Lemma name_good n : matchb field_name n = true -> n <> [] /\ Forall (fun b => np b = true) n.
Proof. intros H. apply matchb_spec in H. split; [intros ->; apply matchb_spec in H; discriminate H|]. refine (alpha_ok_sound np _ _ _ H). vm_compute. reflexivity. Qed.
Lemma value_good v : matchb field_line_rest v = true -> Forall (fun b => vp b = true) v.
Proof. intros H. apply matchb_spec in H. refine (alpha_ok_sound vp _ _ _ H). vm_compute. reflexivity. Qed.
Definition Same (m m' : HL.pm) : Prop := HL.hns m' = HL.hns m /\ HL.hne m' = HL.hne m /\ HL.hvs m' = HL.hvs m /\ HL.hve m' = HL.hve m.
Local Ltac low := let H := fresh in match goal with |- context [HL.lowc ?c =? 0] => destruct (HL.lowc c =? 0) eqn:H end; cbn [negb].
Lemma name_first s k b m : np b = true -> HL.st m = HL.SStart -> HL.hne m = None -> HL.hvs m = None -> HL.hve m = None ->
  exists m', HL.step true true s k (zb b) m = HL.RCont m' /\ HL.st m' = HL.SName /\ HL.hns m' = Some k /\ HL.hne m' = None /\ HL.hvs m' = None /\ HL.hve m' = None.
Proof.
  unfold np. cbv zeta. rewrite !andb_true_iff, !negb_true_iff. intros (((A & B) & C) & D) Q N1 N2 N3. unfold HL.step. rewrite Q. cbv zeta. set (c := zb b) in *. clearbody c.
  replace (c =? 13) with false by lia. replace (c =? 10) with false by lia. low; [|eexists; split; [reflexivity|cbn; auto]]. destruct (c =? 95); [eexists; split; [reflexivity|cbn; auto]|]. replace (c <=? 32) with false by lia. rewrite B, C. eexists. split; [reflexivity|]. cbn. auto.
Qed.
Lemma name_step s k b m : np b = true -> HL.st m = HL.SName -> exists m', HL.step true true s k (zb b) m = HL.RCont m' /\ HL.st m' = HL.SName /\ Same m m'.
Proof.
  unfold np. cbv zeta. rewrite !andb_true_iff, !negb_true_iff. intros (((A & B) & C) & D) Q. unfold HL.step. rewrite Q. set (c := zb b) in *. clearbody c.
  low; [|eexists; split; [reflexivity|]; split; [exact Q|repeat split]]. destruct (c =? 95); [eexists; split; [reflexivity|]; split; [exact Q|repeat split]|]. rewrite C, D. cbn [andb]. replace (c <=? 32) with false by lia. rewrite B. eexists. split; [reflexivity|]. split; [exact Q|repeat split].
Qed.
Lemma same_trans a b c : Same a b -> Same b c -> Same a c. Proof. unfold Same. intuition congruence. Qed.
Lemma name_run s r l : Forall (fun b => np b = true) l -> forall k m, HL.st m = HL.SName -> exists m', HL.run true true s k (octz l ++ r) m = HL.run true true s (k + zlen l) r m' /\ HL.st m' = HL.SName /\ Same m m'.
Proof.
  induction 1 as [|b l P _ IH]; intros k m Q; [exists m; split; [cbn; f_equal; lia|split; [exact Q|repeat split]]|]. destruct (name_step s k b m P Q) as (m1 & S1 & Q1 & E1). destruct (IH (k + 1) m1 Q1) as (m2 & S2 & Q2 & E2).
  exists m2. split; [|split; [exact Q2|exact (same_trans _ _ _ E1 E2)]]. change (octz (b :: l) ++ r) with (zb b :: (octz l ++ r)). cbn [HL.run]. rewrite S1, S2. f_equal. unfold zlen. cbn [length]. lia.
Qed.
Definition ends_well (l : bytes) : Prop := forall a, l <> a ++ [SP].
Lemma value_run s r l : Forall (fun b => vp b = true) l -> forall k m, (HL.st m = HL.SValue \/ (HL.st m = HL.SSpAfter /\ l <> [])) -> ends_well l ->
  exists m', HL.run true true s k (octz l ++ r) m = HL.run true true s (k + zlen l) r m' /\ HL.st m' = HL.SValue /\ HL.hns m' = HL.hns m /\ HL.hne m' = HL.hne m /\ HL.hvs m' = HL.hvs m.
Proof.
  induction 1 as [|b l P _ IH]; intros k m Q W; [destruct Q as [Q|(_ & [])]; [|reflexivity]; exists m; split; [cbn; f_equal; lia|auto]|].
  assert (W' : ends_well l) by (intros a E; apply (W (b :: a)); rewrite E; reflexivity). assert (Nl : zb b = 32 -> l <> []).
  { intros Z E. subst l. apply (W []). f_equal. clear - Z. destruct b; try discriminate Z; reflexivity. }
  assert (St : exists m1, HL.step true true s k (zb b) m = HL.RCont m1 /\ (HL.st m1 = HL.SValue \/ (HL.st m1 = HL.SSpAfter /\ l <> [])) /\ HL.hns m1 = HL.hns m /\ HL.hne m1 = HL.hne m /\ HL.hvs m1 = HL.hvs m).
  { unfold vp in P. cbv zeta in P. rewrite !andb_true_iff, !negb_true_iff in P. destruct P as ((P0 & P1) & P2). unfold HL.step. destruct (zb b =? 32) eqn:Z; [apply Z.eqb_eq in Z as Z'|]; destruct Q as [Q|(Q & _)]; rewrite Q, ?P0, ?P1, ?P2; eexists; (split; [reflexivity|]); cbn; auto. }
  destruct St as (m1 & S1 & Q1 & E1 & E2 & E3). destruct (IH (k + 1) m1 Q1 W') as (m2 & S2 & Q2 & F1 & F2 & F3). exists m2. split; [|repeat split; congruence].
  change (octz (b :: l) ++ r) with (zb b :: (octz l ++ r)). cbn [HL.run]. rewrite S1, S2. f_equal. unfold zlen. cbn [length]. lia.
Qed.
Lemma ltrim_last l b : is_sp_htab b = true -> ltrim (b :: l) <> b :: l.
Proof. intros H E. cbn in E. rewrite H in E. assert (L : forall u, (length (ltrim u) <= length u)%nat) by (induction u as [|c u IH]; [apply le_n|]; cbn; destruct (is_sp_htab c); cbn; lia). specialize (L l). rewrite E in L. cbn in L. lia. Qed.
Lemma trim_ends v : trim v = v -> ends_well v /\ forall l, v <> SP :: l.
Proof.
  intros T. assert (L : forall u, (length (ltrim u) <= length u)%nat) by (induction u as [|c u IH]; [apply le_n|]; cbn; destruct (is_sp_htab c); cbn; lia). unfold trim, rtrim in T.
  assert (T1 : ltrim v = v).
  { destruct v as [|b v]; [reflexivity|]. cbn [ltrim] in *. destruct (is_sp_htab b); [|reflexivity]. exfalso. apply (f_equal (@length _)) in T. rewrite length_rev in T. pose proof (L (rev (ltrim v))) as Q. rewrite length_rev in Q. pose proof (L v). cbn [length] in T. lia. }
  rewrite T1 in T. split.
  - intros a E. apply (f_equal (@rev _)) in T. rewrite rev_involutive, E, rev_app_distr in T. exact (ltrim_last (rev a) SP eq_refl T).
  - intros l ->. exact (ltrim_last l SP eq_refl T1).
Qed.
Lemma field_parts f : field_ok f = true -> matchb field_name (fst f) = true /\ matchb field_line_rest (snd f) = true /\ trim (snd f) = snd f.
Proof. unfold field_ok. rewrite !andb_true_iff, bytes_eqb_eq. tauto. Qed.
Lemma line_len f : zlen (field_line f) = zlen (fst f) + zlen (snd f) + 4.
Proof. unfold field_line, zlen. rewrite length_app. cbn [length]. rewrite length_app. cbn. lia. Qed.
(** The parser stops at the line feed, with the name and the value between
    its pointers. *)
Lemma line_run s r k f : field_ok f = true -> exists m e, HL.run true true s k (octz (field_line f) ++ r) HL.fresh = HL.ODone (k + zlen (field_line f) - 1) m /\
  HL.hns m = Some k /\ HL.hne m = Some (k + zlen (fst f)) /\ HL.hvs m = Some (k + zlen (fst f) + 2) /\ HL.hve m = Some e /\ e = k + zlen (fst f) + 2 + zlen (snd f).
Proof.
  intros Ok. destruct (field_parts _ Ok) as (Fn & Fv & Tv). destruct f as [n v]. cbn [fst snd] in *. destruct (name_good _ Fn) as (Nn & Pn). pose proof (value_good _ Fv) as Pv. destruct (trim_ends _ Tv) as (We & Wf). rewrite line_len. unfold field_line. cbn [fst snd].
  destruct n as [|b n]; [contradiction|]. inversion Pn as [|? ? Pb Pn']; subst. rewrite octz_app, <- app_assoc. change (octz (b :: n) ++ ?t) with (zb b :: (octz n ++ t)). cbn [HL.run].
  destruct (name_first s k b HL.fresh Pb eq_refl eq_refl eq_refl eq_refl) as (m1 & -> & Q1 & A1 & A2 & A3 & A4). destruct (name_run s (octz (COLON :: SP :: v ++ CRLF_b) ++ r) n Pn' (k + 1) m1 Q1) as (m2 & -> & Q2 & B1 & B2 & B3 & B4).
  assert (Zn : zlen (b :: n) = 1 + zlen n) by (unfold zlen; cbn [length]; lia). rewrite Zn. set (k2 := k + 1 + zlen n) in *.
  change (octz (COLON :: SP :: v ++ CRLF_b) ++ r) with (58 :: 32 :: (octz (v ++ CRLF_b) ++ r)). cbn [HL.run]. unfold HL.step at 1. rewrite Q2. change (HL.lowc 58 =? 0) with true. cbn [negb Z.eqb Pos.eqb].
  unfold HL.step at 1. cbn [HL.set_st HL.st Z.eqb Pos.eqb]. rewrite octz_app, <- app_assoc. change (octz CRLF_b ++ r) with (13 :: 10 :: r). set (m3 := HL.set_st HL.SSpBefore (HL.set_hne k2 m2)).
  destruct v as [|c v].
  - cbn [octz map app HL.run]. unfold HL.step at 1. subst m3. cbn [HL.set_st HL.set_hne HL.st Z.eqb Pos.eqb]. unfold HL.step at 1. cbn [HL.set_st HL.set_hve HL.set_hvs HL.set_hne HL.st Z.eqb Pos.eqb]. do 2 eexists. change (zlen (@nil byte)) with 0. split; [f_equal; subst k2; lia|].
    cbn [HL.set_st HL.set_hve HL.set_hvs HL.set_hne HL.hns HL.hne HL.hvs HL.hve]. split; [congruence|]. split; [f_equal; subst k2; lia|]. split; [f_equal; subst k2; lia|]. split; [reflexivity|]. subst k2. lia.
  - inversion Pv as [|? ? Pc Pv']; subst. change (octz (c :: v) ++ ?t) with (zb c :: (octz v ++ t)). cbn [HL.run]. unfold vp in Pc. cbv zeta in Pc. rewrite !andb_true_iff, !negb_true_iff in Pc. destruct Pc as ((P0 & P1) & P2).
    assert (P3 : (zb c =? 32) = false) by (apply Z.eqb_neq; intros Z; apply (Wf v); f_equal; clear - Z; destruct c; try discriminate Z; reflexivity).
    unfold HL.step at 1. subst m3. cbn [HL.set_st HL.set_hne HL.st]. rewrite P0, P1, P2, P3. set (m4 := HL.set_st HL.SValue _).
    destruct (value_run s (13 :: 10 :: r) v Pv' (k2 + 1 + 1 + 1) m4 (or_introl eq_refl)) as (m5 & -> & Q5 & C1 & C2 & C3); [intros a E; apply (We (c :: a)); rewrite E; reflexivity|].
    cbn [HL.run]. unfold HL.step at 1. rewrite Q5. cbn [Z.eqb Pos.eqb]. unfold HL.step at 1. cbn [HL.set_st HL.set_hve HL.st Z.eqb Pos.eqb]. assert (Zv : zlen (c :: v) = 1 + zlen v) by (unfold zlen; cbn [length]; lia). rewrite Zv.
    do 2 eexists. split; [f_equal; subst k2; lia|]. subst m4 k2. cbn [HL.set_st HL.set_hve HL.set_hvs HL.set_hne HL.hns HL.hne HL.hvs HL.hve] in *. split; [congruence|]. split; [rewrite C2; f_equal; lia|]. split; [rewrite C3; f_equal; lia|]. split; [reflexivity|]. lia.
Qed.

(** ** The head *)
Definition zfl (f : field) : list Z * list Z := (octz (fst f), octz (snd f)).
Lemma slice_mid (a b c : list Z) i n : i = zlen a -> n = zlen b -> HL.slice (a ++ b ++ c) i n = b.
Proof. unfold HL.slice, zlen. intros -> ->. rewrite !Nat2Z.id, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r. Qed.
Lemma parse_at p l : HL.parse true true (p ++ l) (zlen p) HL.fresh = HL.run true true (p ++ l) (zlen p) l HL.fresh.
Proof. unfold HL.parse, zlen. rewrite Nat2Z.id, skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.
Lemma lines_read fs r : Forall (fun f => field_ok f = true) fs -> forall p fuel acc, (length fs < fuel)%nat ->
  read_lines fuel (p ++ octz (flat_map field_line fs ++ CRLF_b) ++ r) (zlen p) acc = LAll (acc ++ map zfl fs) (zlen p + zlen (flat_map field_line fs) + 2).
Proof.
  induction 1 as [|f fs Ok _ IH]; intros p fuel acc L; (destruct fuel as [|fuel]; [cbn in L; lia|]); cbn [read_lines]; rewrite parse_at.
  - cbn [flat_map app]. change (octz CRLF_b ++ r) with (13 :: 10 :: r). cbn [HL.run]. unfold HL.step at 1. cbn [HL.fresh HL.init HL.st Z.eqb Pos.eqb]. unfold HL.step at 1. cbn [HL.set_st HL.st Z.eqb Pos.eqb]. rewrite app_nil_r. f_equal. unfold zlen. cbn. lia.
  - cbn [flat_map]. set (t := octz (flat_map field_line fs ++ CRLF_b) ++ r) in *.
    assert (Ew : octz ((field_line f ++ flat_map field_line fs) ++ CRLF_b) ++ r = octz (field_line f) ++ t) by (unfold t; rewrite <- !app_assoc, !octz_app, <- !app_assoc; reflexivity). rewrite Ew.
    destruct (line_run (p ++ octz (field_line f) ++ t) t (zlen p) f Ok) as (m & e & -> & A1 & A2 & A3 & A4 & Ee). rewrite A1, A2, A3, A4. subst e.
    assert (Ln : octz (field_line f) = octz (fst f) ++ [58; 32] ++ octz (snd f) ++ [13; 10]) by (unfold field_line; rewrite octz_app; change (octz (COLON :: SP :: ?x)) with ([58; 32] ++ octz x); rewrite octz_app; reflexivity).
    replace (HL.slice _ (zlen p) (zlen p + zlen (fst f) - zlen p)) with (octz (fst f)).
    2:{ symmetry. rewrite Ln, <- !app_assoc. apply slice_mid; [reflexivity|]. unfold zlen. rewrite octz_len. lia. }
    replace (HL.slice _ (zlen p + zlen (fst f) + 2) _) with (octz (snd f)).
    2:{ symmetry. rewrite Ln, <- !app_assoc, (app_assoc p), (app_assoc (p ++ octz (fst f))). apply slice_mid; unfold zlen; rewrite ?length_app, !octz_len; cbn [length]; lia. }
    rewrite app_assoc. replace (zlen p + zlen (field_line f) - 1 + 1) with (zlen (p ++ octz (field_line f))) by (unfold zlen; rewrite length_app, octz_len; lia).
    cbn [length] in L. unfold t. rewrite IH by lia. cbn [map]. rewrite <- app_assoc. f_equal. unfold zlen. rewrite !length_app, octz_len. lia.
Qed.
(** The first line. *)
Definition oz (a b : option Z) : bool := match a, b with Some x, Some y => x =? y | None, None => true | _, _ => false end.
Definition there_ok (o : SL.out) (c : nat) : bool := match o with
  | SL.OAgain k s => (match SL.s_q s with SL.SSpaceAfter => true | _ => false end) && (k =? 12) && (SL.s_major s =? 1) && (SL.s_minor s =? 1) && (SL.s_code s =? Z.of_nat c) && (SL.s_count s =? 3) && oz (SL.s_start s) (Some 9) && oz (SL.s_end s) None && oz (SL.s_ls s) (Some 0) | _ => false end.
Lemma oz_eq a b : oz a b = true -> a = b. Proof. destruct a, b; cbn; try discriminate; [|reflexivity]. intros H. apply Z.eqb_eq in H. congruence. Qed.
Lemma codes_there : forallb (fun c => there_ok (SL.run 0 (octz (s_HTTP11 ++ SP :: st_bytes c)) st_ini) c) (seq 200 400) = true. Proof. vm_compute. reflexivity. Qed.
Lemma there_is o c : there_ok o c = true -> o = SL.OAgain 12 (SL.St SL.SSpaceAfter 1 1 (Z.of_nat c) 3 (Some 9) None (Some 0)).
Proof.
  destruct o as [k [q ma mi c' n a e ls]|k s|s]; try discriminate. unfold there_ok. cbn [SL.s_q SL.s_major SL.s_minor SL.s_code SL.s_count SL.s_start SL.s_end SL.s_ls]. rewrite !andb_true_iff, !Z.eqb_eq.
  intros ((((((((H1 & ->) & ->) & ->) & ->) & ->) & H2) & H3) & H4). apply oz_eq in H2, H3, H4. subst. destruct q; try discriminate H1. reflexivity.
Qed.
Lemma in_range c : (200 <= c < 600)%nat -> In c (seq 200 400). Proof. intros B. apply in_seq. lia. Qed.
Lemma code_run c : (200 <= c < 600)%nat -> SL.run 0 (octz (s_HTTP11 ++ SP :: st_bytes c)) st_ini = SL.OAgain 12 (SL.St SL.SSpaceAfter 1 1 (Z.of_nat c) 3 (Some 9) None (Some 0)).
Proof. intros B. pose proof codes_there as H. rewrite forallb_forall in H. specialize (H c (in_range c B)). cbv beta in H. apply there_is in H. exact H. Qed.
Definition tp (b : byte) : bool := let c := zb b in negb (c =? 10) && negb (c =? 13).
Lemma why_good w : matches reason_phrase w -> Forall (fun b => tp b = true) w.
Proof. intros H. refine (alpha_ok_sound tp _ _ _ H). vm_compute. reflexivity. Qed.
Lemma why_run r l : Forall (fun b => tp b = true) l -> forall k s, SL.s_q s = SL.SText -> SL.run k (octz l ++ r) s = SL.run (k + zlen l) r s.
Proof.
  induction 1 as [|b l P _ IH]; intros k s Q; [cbn; f_equal; lia|]. change (octz (b :: l) ++ r) with (zb b :: (octz l ++ r)). cbn [SL.run]. unfold SL.step. rewrite Q. unfold tp in P. cbv zeta in P. rewrite andb_true_iff, !negb_true_iff in P. destruct P as (-> & ->). rewrite (IH _ _ Q). f_equal. unfold zlen. cbn [length]. lia.
Qed.
Definition first_line (c : nat) (why : bytes) : bytes := s_HTTP11 ++ SP :: st_bytes c ++ SP :: why ++ CRLF_b.
Lemma status_read c why r : (200 <= c < 600)%nat -> matches reason_phrase why -> let s := SL.parse (octz (first_line c why) ++ r) 0 st_ini in
  SL.r_rc s = 0 /\ SL.r_pos s = Some (zlen (first_line c why)) /\ SL.r_version s = Some 1001 /\ SL.r_start s = Some 9 /\ SL.r_end s = Some (13 + zlen why) /\ SL.r_code s = Z.of_nat c.
Proof.
  intros B W. cbv zeta. unfold SL.parse. cbn [Z.to_nat skipn].
  assert (E : octz (first_line c why) ++ r = octz (s_HTTP11 ++ SP :: st_bytes c) ++ 32 :: octz why ++ 13 :: 10 :: r).
  { unfold first_line. change (s_HTTP11 ++ SP :: st_bytes c ++ SP :: why ++ CRLF_b) with ((s_HTTP11 ++ SP :: st_bytes c) ++ SP :: why ++ CRLF_b). rewrite octz_app, <- app_assoc. f_equal. change (octz (SP :: ?x)) with (32 :: octz x). cbn [app]. f_equal. rewrite octz_app, <- app_assoc. reflexivity. }
  rewrite E. assert (Rn : SL.run 0 (octz (s_HTTP11 ++ SP :: st_bytes c) ++ 32 :: octz why ++ 13 :: 10 :: r) st_ini = SL.ODone (14 + zlen why) (SL.St SL.SAlmost 1 1 (Z.of_nat c) 3 (Some 9) (Some (13 + zlen why)) (Some 0))).
  { rewrite SL.run_app, (code_run _ B). cbn [SL.run]. unfold SL.step at 1. cbn [SL.s_q Z.eqb Pos.eqb orb]. rewrite (why_run _ _ (why_good _ W)) by reflexivity. cbn [SL.run]. unfold SL.step at 1. cbn [SL.setq SL.s_q Z.eqb Pos.eqb]. unfold SL.step at 1. cbn [SL.setq SL.s_q SL.s_major SL.s_minor SL.s_code SL.s_count SL.s_start SL.s_end SL.s_ls Z.eqb Pos.eqb]. f_equal; [lia|]. f_equal. f_equal. lia. }
  rewrite Rn.
  assert (Lf : zlen (first_line c why) = 15 + zlen why) by (unfold zlen, first_line; rewrite length_app; change (length s_HTTP11) with 8%nat; cbn [length]; rewrite length_app; change (length (st_bytes c)) with 3%nat; cbn [length]; rewrite length_app; change (length CRLF_b) with 2%nat; lia). rewrite Lf. unfold SL.r_start, SL.r_end, SL.r_code. cbn [SL.finish SL.r_rc SL.r_pos SL.r_version SL.r_st SL.setq SL.s_start SL.s_end SL.s_code SL.s_major SL.s_minor]. repeat split; f_equal; lia.
Qed.

(** ** A response of the origin *)
Definition resp_head (r : resp) : bytes := head_text (r_code r) (r_why r) (resp_fields r).
Lemma resp_split m r : resp_text m r = resp_head r ++ resp_body m r. Proof. apply text_head. Qed.
Lemma head_first r : resp_head r = first_line (r_code r) (r_why r) ++ (flat_map field_line (resp_fields r) ++ CRLF_b).
Proof. unfold resp_head, head_text, first_line. repeat (cbn [app]; rewrite <- ?app_assoc). reflexivity. Qed.

Lemma dec_fine n : field_ok (n_length, dec n) = true.
Proof. rewrite <- (Nat2N.id n) at 1. exact (NgxFwd.cl_field_ok (N.of_nat n)). Qed.
Lemma dec_read n : (Z.of_nat n < 2 ^ 63) -> HP.spec_atoof (map Integers.Byte.repr (octz (dec n))) = Z.of_nat n.
Proof.
  intros B. destruct (dec_ok n) as (M & V). replace (map Integers.Byte.repr (octz (dec n))) with (BridgePrh.cbs (dec n)) by (unfold octz; rewrite map_map; reflexivity). rewrite BridgePrh.spec_atoof_eq.
  rewrite (NgxLength.atoof_ok (dec n) n); [lia| | |exact V|lia].
  - intros E. rewrite E in M. apply matchb_spec in M. discriminate M.
  - apply (alpha_ok_sound NgxReqLine.is_digit content_length); [vm_compute; reflexivity|exact M].
Qed.
Lemma other_ok f : other_field f = true -> field_ok f = true. Proof. unfold other_field. rewrite !andb_true_iff. tauto. Qed.
Lemma fields_good r : resp_ok r -> Forall (fun f => field_ok f = true) (resp_fields r).
Proof.
  intros [_ _ _ A B C]. rewrite forallb_forall in A, B, C. apply Forall_forall. intros f I. unfold resp_fields in I. rewrite !in_app_iff in I. cbn [In] in I.
  destruct I as [I|[I|[I|[[<-|[]]|I]]]]; [exact (other_ok _ (A _ I))|unfold len_field in I; destruct (no_body (r_code r)); [destruct I|destruct I as [<-|[]]; apply dec_fine]|exact (other_ok _ (B _ I))|destruct (r_keep r); vm_compute; reflexivity|exact (other_ok _ (C _ I))].
Qed.
(** What the proxy finds in the octets of a response of the origin, whatever
    comes behind. *)
Definition seen (r : resp) : uhead := Uh (Z.of_nat (r_code r)) (octz (st_bytes (r_code r) ++ SP :: r_why r)) 1001 (map zfl (resp_fields r)) (length (resp_head r)).
Theorem head_read m r z : resp_ok r -> read_head (octz (resp_text m r) ++ z) = Some (seen r).
Proof.
  intros Ok. rewrite resp_split, octz_app, <- app_assoc. set (z' := octz (resp_body m r) ++ z). clearbody z'. rewrite head_first, octz_app, <- app_assoc. unfold read_head. fold st_ini. cbv zeta.
  pose proof (ro_code _ Ok) as Bc. pose proof (ro_why _ Ok) as Bw. unfold reason_good in Bw. apply andb_true_iff in Bw as (Bw & _). apply matchb_spec in Bw. set (t := octz (flat_map field_line (resp_fields r) ++ CRLF_b) ++ z').
  destruct (status_read (r_code r) (r_why r) t Bc Bw) as (-> & -> & -> & -> & -> & ->). cbn [Z.eqb].
  replace (zlen (first_line (r_code r) (r_why r))) with (zlen (octz (first_line (r_code r) (r_why r)))) by (unfold zlen; rewrite octz_len; reflexivity). unfold t. rewrite (lines_read _ _ (fields_good _ Ok)).
  - cbn [app]. unfold seen. f_equal. f_equal.
    + unfold first_line. change (s_HTTP11 ++ SP :: ?x) with ((s_HTTP11 ++ [SP]) ++ x). change (st_bytes (r_code r) ++ SP :: r_why r ++ CRLF_b) with ((st_bytes (r_code r) ++ SP :: r_why r) ++ CRLF_b).
      rewrite (octz_app (s_HTTP11 ++ [SP])), (octz_app (st_bytes (r_code r) ++ SP :: r_why r)), <- !(app_assoc (A := Z)). apply slice_mid; [reflexivity|]. unfold zlen. rewrite octz_len, length_app. change (length (st_bytes (r_code r))) with 3%nat. cbn [length]. lia.
    + rewrite (f_equal (@length byte) (head_first r)). unfold zlen. rewrite octz_len, !length_app. change (length CRLF_b) with 2%nat. lia.
  - rewrite !length_app, !octz_len, !length_app. assert (L : forall fs, (length fs <= length (flat_map field_line fs))%nat) by (induction fs as [|f fs IH]; [apply le_n|]; cbn [flat_map length]; rewrite length_app; pose proof (line_len f); unfold zlen in *; try lia). specialize (L (resp_fields r)). lia.
Qed.

(** ** The length of the body *)
Lemma other_decide d f : other_field f = true -> decide_one d (zfl f) = Some d.
Proof.
  unfold other_field. rewrite !andb_true_iff, !negb_true_iff. intros (((_ & A) & B) & C). unfold decide_one.
  assert (Lk : HI.key (zfl f) = octz (lower (fst f))) by (unfold HI.key, zfl, HH.lower, lower, octz; cbn [fst]; rewrite !map_map; apply map_ext; intros b; destruct b; reflexivity). rewrite Lk.
  assert (E : forall x y, bytes_eqb x y = false -> PR.zl_eqb (octz x) (octz y) = false).
  { intros x y H. apply not_true_is_false. intros Q. apply PR.zl_eqb_eq in Q. apply octz_inj in Q. subst. rewrite (proj2 (bytes_eqb_eq y y) eq_refl) in H. discriminate H. }
  unfold zs. change n_cl with s_content_length. change n_te with s_transfer_encoding. change n_co with s_connection. rewrite (E _ _ A), (E _ _ B), (E _ _ C). reflexivity.
Qed.
Lemma others_decide fs : forallb other_field fs = true -> forall d gs, decide_all d (map zfl fs ++ gs) = decide_all d gs.
Proof. induction fs as [|f fs IH]; intros H d gs; [reflexivity|]. cbn [forallb] in H. apply andb_true_iff in H as (H1 & H2). cbn [map app decide_all]. rewrite (other_decide _ _ H1). exact (IH H2 d gs). Qed.
(** A 204 or a 304 has no length; each other response has that of its body. *)
Definition said (r : resp) : option Z := if no_body (r_code r) then None else Some (Z.of_nat (length (r_body r))).
Theorem head_len r : resp_ok r -> Z.of_nat (length (r_body r)) < 2 ^ 63 -> exists c, decide_head (seen r) = Some (Deci (said r) false c).
Proof.
  intros [_ _ _ A B C] L. unfold decide_head, seen. cbn [uh_ver uh_fs]. change (1001 <? 1001) with false. unfold resp_fields. rewrite !map_app, (others_decide _ A).
  assert (D1 : forall gs, decide_all (Deci None false false) (map zfl (len_field r) ++ gs) = decide_all (Deci (said r) false false) gs).
  { intros gs. unfold len_field, said. destruct (no_body (r_code r)); [reflexivity|]. cbn [map app decide_all]. unfold decide_one. cbn [zfl fst snd].
    change (PR.zl_eqb (HI.key (octz n_length, octz (dec (length (r_body r))))) (zs n_cl)) with true. rewrite (dec_read _ L). cbn [de_len de_chunked de_close orb]. replace (Z.of_nat (length (r_body r)) =? HP.NGX_ERROR) with false by (symmetry; apply Z.eqb_neq; unfold HP.NGX_ERROR; lia). reflexivity. }
  rewrite D1, (others_decide _ B). cbn [map app decide_all].
  assert (D2 : exists c, decide_one (Deci (said r) false false) (zfl (n_connection, if r_keep r then v_keep else v_close)) = Some (Deci (said r) false c)).
  { unfold decide_one. cbn [zfl fst snd]. change (PR.zl_eqb (HI.key (octz n_connection, _)) (zs n_cl)) with false. change (PR.zl_eqb (HI.key (octz n_connection, _)) (zs n_te)) with false. change (PR.zl_eqb (HI.key (octz n_connection, _)) (zs n_co)) with true. eexists. reflexivity. }
  destruct D2 as (c & ->). exists c. pose proof (others_decide _ C (Deci (said r) false c) []) as Q. rewrite app_nil_r in Q. exact Q.
Qed.
Lemma bare_is c : (Z.of_nat c =? 204) || (Z.of_nat c =? 304) = no_body c.
Proof. unfold no_body. f_equal; [destruct (Nat.eqb_spec c 204)|destruct (Nat.eqb_spec c 304)]; lia. Qed.
(** The body that the proxy waits for has the length of the one that is there. *)
Corollary frame_len m r d : resp_ok r -> Z.of_nat (length (r_body r)) < 2 ^ 63 -> decide_head (seen r) = Some d -> up_frame (is_head m) (uh_code (seen r)) d = FLen (zlen (resp_body m r)).
Proof.
  intros Ok L E. destruct (head_len r Ok L) as (c & E'). rewrite E' in E. injection E as <-. unfold up_frame, bare, resp_body, is_head, seen, said. cbn [uh_code de_chunked de_len].
  rewrite <- orb_assoc, bare_is. destruct (bytes_eqb m s_HEAD); [reflexivity|]. destruct (no_body (r_code r)); reflexivity.
Qed.
