(** * The URI helpers of [http_msg_last_lf] against [HapReq] *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders HapReq.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Glob Callee Mach UriM MachStage.
From FvH1B Require Import HeadBase HeadHd.
Import ListNotations.
Local Open Scope Z_scope.

Lemma beqb_o2bs u : forall v, UriM.beqb (o2bs u) (o2bs v) = bytes_eqb u v.
Proof.
  induction u as [|a u IH]; intros [|b v]; try reflexivity. cbn [o2bs map UriM.beqb bytes_eqb]. fold (o2bs u) (o2bs v). rewrite IH. f_equal.
  unfold bu. destruct (byte_eqb a b) eqn:E; [apply byte_eqb_eq in E; subst b; apply Z.eqb_refl|]. apply Z.eqb_neq. intros Q. apply o2b_inj in Q. subst b.
  rewrite (proj2 (byte_eqb_eq a a) eq_refl) in E. discriminate.
Qed.
Lemma u_alnum c : isalnum_z (bu (o2b c)) || (bu (o2b c) =? 43) || (bu (o2b c) =? 45) || (bu (o2b c) =? 46) =
  is_alnum c || byte_eqb c Init.Byte.x2b || byte_eqb c Init.Byte.x2d || byte_eqb c Init.Byte.x2e.
Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma u_alpha c : isalpha_z (bu (o2b c)) = is_alpha c. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma u_digit c : isdigit_z (bu (o2b c)) = is_digit c. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma u_colon c : (bu (o2b c) =? 58) = byte_eqb c COLON. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma u_slash c : (bu (o2b c) =? 47) = byte_eqb c Init.Byte.x2f. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma u_stop c : (bu (o2b c) =? 47) || (bu (o2b c) =? 63) || (bu (o2b c) =? 35) = byte_eqb c Init.Byte.x2f || byte_eqb c Init.Byte.x3f || byte_eqb c Init.Byte.x23.
Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma u_at c : (bu (o2b c) =? 64) = byte_eqb c Init.Byte.x40. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma dig_colon c : is_digit c = true -> byte_eqb c COLON = false. Proof. destruct c; vm_compute; intros H; first [reflexivity|discriminate]. Qed.

Section URI.
Variable Y : bytes.
Local Notation x := (o2bs Y).
Local Notation seg := (seg Y).
Local Notation Cur := (Cur Y).

Lemma cur_ub i c y : Cur i c y -> ub x i = bu (o2b c).
Proof. intros C. unfold ub. pose proof (cur_bat Y i c y C) as E. unfold bat in E. rewrite E. reflexivity. Qed.
Lemma usub_seg p l : 0 <= l -> usub x p l = o2bs (seg p (p + l)).
Proof. exact (sub_seg Y p l). Qed.
Lemma seg_cons i e c y : Cur i c y -> i < e -> e <= nb x -> seg i e = c :: seg (i + 1) e.
Proof. intros C H1 H2. pose proof C as [H0 _]. rewrite (seg_split Y i (i + 1) e), (seg_one Y _ _ _ C) by lia. reflexivity. Qed.

(** ** The scheme *)
Lemma sch_span_ok f : forall i e acc, 0 <= i <= e -> e <= nb x -> e - i <= Z.of_nat f ->
  let p := sch_span x f i e in i <= p <= e /\
  scheme_tail acc (seg i e) = if (p <? e) && (ub x p =? 58) && (p + 1 <? e) && (ub x (p + 1) =? 47) && (p + 2 <? e) && (ub x (p + 2) =? 47)
    then Some (rev acc ++ seg i (p + 3), seg (p + 3) e) else None.
Proof.
  assert (Nil : forall i acc, scheme_tail acc (seg i i) = if (i <? i) && (ub x i =? 58) && (i + 1 <? i) && (ub x (i + 1) =? 47) && (i + 2 <? i) && (ub x (i + 2) =? 47)
    then Some (rev acc ++ seg i (i + 3), seg (i + 3) i) else None) by (intros i acc; rewrite seg_nil, Z.ltb_irrefl; reflexivity).
  induction f as [|f IH]; intros i e acc Hi He Hf; cbn [sch_span]; cbv zeta.
  - assert (i = e) as -> by lia. split; [lia|apply Nil].
  - destruct (i <? e) eqn:Ei; cbn [andb]; [|apply Z.ltb_ge in Ei; assert (i = e) as -> by lia; split; [lia|apply Nil]].
    apply Z.ltb_lt in Ei. destruct (cur_ex Y i ltac:(lia)) as (c & y & C). rewrite (cur_ub _ _ _ C), u_alnum. rewrite (seg_cons i e c y C Ei He). cbn [scheme_tail].
    destruct (_ || _) eqn:Ea.
    + destruct (IH (i + 1) e (c :: acc) ltac:(lia) He ltac:(lia)) as (B & S). split; [lia|]. rewrite S. set (p := sch_span x f (i + 1) e) in *.
      destruct (_ && _) eqn:Ep; [|reflexivity]. rewrite !andb_true_iff in Ep. destruct Ep as ((_ & Q) & _). apply Z.ltb_lt in Q.
      rewrite (seg_cons i (p + 3) c y C) by lia. cbn [rev]. rewrite <- app_assoc. reflexivity.
    + split; [lia|]. rewrite (proj2 (Z.ltb_lt i e) Ei), (cur_ub _ _ _ C), u_colon. cbn [andb].
      destruct (i + 1 <? e) eqn:E1; [|apply Z.ltb_ge in E1; assert (i + 1 = e) as <- by lia; rewrite seg_nil, !andb_false_r; reflexivity].
      apply Z.ltb_lt in E1. destruct (cur_ex Y (i + 1) ltac:(lia)) as (c1 & y1 & C1). rewrite (seg_cons (i + 1) e c1 y1 C1 E1 He), (cur_ub _ _ _ C1), u_slash. replace (i + 1 + 1) with (i + 2) by lia.
      destruct (i + 2 <? e) eqn:E2; [|apply Z.ltb_ge in E2; assert (i + 2 = e) as <- by lia; rewrite seg_nil, !andb_false_r; reflexivity].
      apply Z.ltb_lt in E2. destruct (cur_ex Y (i + 2) ltac:(lia)) as (c2 & y2 & C2). rewrite (seg_cons (i + 2) e c2 y2 C2 E2 He), (cur_ub _ _ _ C2), u_slash. replace (i + 2 + 1) with (i + 3) by lia.
      rewrite !andb_true_r. destruct (_ && _ && _); [|reflexivity]. do 2 f_equal. f_equal.
      rewrite (seg_cons i (i + 3) c y C), (seg_cons (i + 1) (i + 3) c1 y1 C1) by lia. replace (i + 1 + 1) with (i + 2) by lia. rewrite (seg_cons (i + 2) (i + 3) c2 y2 C2) by lia.
      replace (i + 2 + 1) with (i + 3) by lia. rewrite seg_nil. reflexivity.
Qed.
Lemma scheme_ok u n : 0 <= u -> 0 < n -> u + n <= nb x ->
  match scheme_m x u n with
  | Some (a, k) => a = u /\ 0 < k <= n /\ parse_scheme (seg u (u + n)) = Some (seg u (u + k), seg (u + k) (u + n))
  | None => parse_scheme (seg u (u + n)) = None
  end.
Proof.
  intros Hu Hn He. unfold scheme_m. cbv zeta. destruct (cur_ex Y u ltac:(lia)) as (c & y & C). rewrite (cur_ub _ _ _ C), u_alpha, (seg_cons u (u + n) c y C) by lia. cbn [parse_scheme].
  destruct (is_alpha c); [|reflexivity]. destruct (sch_span_ok (Z.to_nat n) (u + 1) (u + n) [c] ltac:(lia) He ltac:(lia)) as (B & S). rewrite S. set (p := sch_span x _ _ _) in *.
  destruct (_ && _) eqn:Ep; [|reflexivity]. rewrite !andb_true_iff in Ep. destruct Ep as ((_ & Q) & _). apply Z.ltb_lt in Q. split; [reflexivity|]. split; [lia|].
  replace (u + (p + 3 - u)) with (p + 3) by lia. rewrite (seg_cons u (p + 3) c y C) by lia. reflexivity.
Qed.

(** ** The authority *)
Lemma auth_scan_ok f : forall i e st, 0 <= st <= i -> i <= e -> e <= nb x -> e - i <= Z.of_nat f ->
  let '(st', p) := UriM.auth_scan x f i e st in st <= st' <= p /\ p <= e /\ auth_take (rev (seg st i)) (seg i e) = seg st' p.
Proof.
  induction f as [|f IH]; intros i e st Hs Hi He Hf; cbn [UriM.auth_scan].
  - assert (i = e) as -> by lia. rewrite seg_nil. cbn [auth_take]. rewrite rev_involutive. split; [lia|]. split; [lia|reflexivity].
  - destruct (i <? e) eqn:Ei; cbn [andb]; [|apply Z.ltb_ge in Ei; assert (i = e) as -> by lia; rewrite seg_nil; cbn [auth_take]; rewrite rev_involutive; split; [lia|]; split; [lia|reflexivity]].
    apply Z.ltb_lt in Ei. destruct (cur_ex Y i ltac:(lia)) as (c & y & C). rewrite (cur_ub _ _ _ C), u_stop, u_at, (seg_cons i e c y C Ei He). cbn [auth_take].
    destruct (_ || _); cbn [negb]; [rewrite rev_involutive; split; [lia|]; split; [lia|reflexivity]|].
    destruct (byte_eqb c Init.Byte.x40).
    + pose proof (IH (i + 1) e (i + 1) ltac:(lia) ltac:(lia) He ltac:(lia)) as K. rewrite seg_nil in K. destruct (UriM.auth_scan _ _ _ _ _) as [st' p]. destruct K as (B1 & B2 & K). split; [lia|]. split; [lia|exact K].
    + pose proof (IH (i + 1) e st ltac:(lia) ltac:(lia) He ltac:(lia)) as K. erewrite seg_rev in K; [|lia|exact C]. destruct (UriM.auth_scan _ _ _ _ _) as [st' p]. destruct K as (B1 & B2 & K). split; [lia|]. split; [lia|exact K].
Qed.
Lemma auth_ok u n : 0 <= u -> 0 <= n -> u + n <= nb x ->
  let '(aa, al) := auth_m x u n in u <= aa /\ 0 <= al /\ aa + al <= u + n /\ parse_authority (seg u (u + n)) = seg aa (aa + al).
Proof.
  intros Hu Hn He. unfold auth_m. pose proof (auth_scan_ok (Z.to_nat n) u (u + n) u ltac:(lia) ltac:(lia) He ltac:(lia)) as K. rewrite seg_nil in K.
  destruct (UriM.auth_scan _ _ _ _ _) as [st p]. destruct K as (B1 & B2 & K). split; [lia|]. split; [lia|]. split; [lia|]. replace (st + (p - st)) with p by lia. exact K.
Qed.

(** ** The port *)
Lemma nd_ok f : forall st p, 0 <= st <= p -> p <= nb x -> p - st <= Z.of_nat f ->
  let q := nd_back x f st p in st <= q <= p /\ let (ds, r) := span is_digit (rev (seg st p)) in
  (q = st /\ r = [] /\ (st < p -> exists c y, Cur st c y /\ is_digit c = true)) \/
  (q < p /\ exists c y, Cur q c y /\ is_digit c = false /\ r = c :: rev (seg st q) /\ rev ds = seg (q + 1) p).
Proof.
  induction f as [|f IH]; intros st p Hs Hp Hf; cbn [nd_back]; cbv zeta.
  - assert (p = st) as -> by lia. rewrite seg_nil. split; [lia|]. cbn. left. split; [reflexivity|]. split; [reflexivity|lia].
  - destruct (st <? p) eqn:E; [|apply Z.ltb_ge in E; assert (p = st) as -> by lia; rewrite seg_nil; split; [lia|]; cbn; left; split; [reflexivity|]; split; [reflexivity|lia]].
    apply Z.ltb_lt in E. destruct (cur_ex Y (p - 1) ltac:(lia)) as (c & y & C). rewrite (cur_ub _ _ _ C), u_digit.
    assert (Er : rev (seg st p) = c :: rev (seg st (p - 1))) by (replace p with (p - 1 + 1) at 1 by lia; erewrite seg_rev; [reflexivity|lia|exact C]). rewrite Er. cbn [span].
    destruct (is_digit c) eqn:D.
    + destruct (IH st (p - 1) ltac:(lia) ltac:(lia) ltac:(lia)) as (B & K). cbv zeta in B, K. set (q := nd_back _ _ _ _) in *. split; [lia|]. destruct (span is_digit _) as [ds r].
      destruct K as [(K1 & K2 & K3)|(K0 & c' & y' & K1 & K2 & K3 & K4)].
      * left. split; [exact K1|]. split; [exact K2|]. intros _. destruct (Z.eq_dec st (p - 1)) as [-> |N]; [exists c, y; auto|apply K3; lia].
      * right. split; [lia|]. exists c', y'. split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. cbn [rev]. rewrite K4. replace p with (p - 1 + 1) at 2 by lia. erewrite (seg_snoc Y (q + 1)); [reflexivity|lia|exact C].
    + split; [lia|]. right. split; [lia|]. exists c, y. split; [exact C|]. split; [exact D|]. split; [reflexivity|]. replace (p - 1 + 1) with p by lia. rewrite seg_nil. reflexivity.
Qed.
Lemma port_ok a l : 0 <= a -> 0 <= l -> a + l <= nb x ->
  match port_m x a l with
  | Some (pa, pl) => 0 <= pl < l /\ 0 <= pa /\ pa + pl <= nb x /\ host_port (seg a (a + l)) = Some (seg pa (pa + pl)) /\ host_part (seg a (a + l)) = seg a (a + (l - (pl + 1)))
  | None => host_port (seg a (a + l)) = None /\ host_part (seg a (a + l)) = seg a (a + l)
  end.
Proof.
  intros Ha Hl He. unfold port_m, host_part. destruct (l =? 0) eqn:E0; [apply Z.eqb_eq in E0; subst l; rewrite Z.add_0_r, seg_nil; auto|]. apply Z.eqb_neq in E0. cbv zeta.
  assert (Hp : host_port (seg a (a + l)) = let (ds, r) := span is_digit (rev (seg a (a + l))) in match r with c :: _ => if byte_eqb c COLON then Some (rev ds) else None | [] => None end).
  { unfold host_port. pose proof (seg_len Y a (a + l) ltac:(lia) He) as L. destruct (seg a (a + l)); [cbn in L; lia|reflexivity]. }
  destruct (nd_ok (Z.to_nat l) a (a + l) ltac:(lia) He ltac:(lia)) as (B & K). cbv zeta in B, K. set (q := nd_back _ _ _ _) in *. destruct (span is_digit _) as [ds r].
  destruct K as [(K1 & -> & K3)|(K0 & c & y & K1 & K2 & -> & K4)].
  - destruct (K3 ltac:(lia)) as (c & y & C & D). rewrite K1, (cur_ub _ _ _ C), u_colon, (dig_colon c D). cbn [negb]. rewrite Hp. auto.
  - rewrite (cur_ub _ _ _ K1), u_colon. destruct (byte_eqb c COLON); cbn [negb]; [|rewrite Hp; auto]. rewrite Hp, K4.
    pose proof (seg_len Y a (a + l) ltac:(lia) He) as L1. pose proof (seg_len Y (q + 1) (a + l) ltac:(lia) He) as L2.
    assert (Part : firstn (length (seg a (a + l)) - length (seg (q + 1) (a + l)) - 1) (seg a (a + l)) = seg a q).
    { unfold HeadBase.seg at 3. rewrite firstn_firstn. unfold HeadBase.seg at 3. f_equal. lia. }
    rewrite Part. destruct (q + 1 =? a + l) eqn:E1.
    + apply Z.eqb_eq in E1. split; [lia|]. split; [lia|]. split; [lia|]. rewrite E1, Z.add_0_r, !seg_nil. split; [reflexivity|]. f_equal. lia.
    + apply Z.eqb_neq in E1. split; [lia|]. split; [lia|]. split; [lia|]. replace (q + 1 + (a + l - q - 1)) with (a + l) by lia. split; [reflexivity|]. f_equal. lia.
Qed.

(** ** Default ports and the two ways to name a host *)
Lemma defport_ok s pa pl : 0 <= pl -> 0 <= pa -> pa + pl <= nb x -> defport_m x (Some (o2bs s)) pa pl = default_port (Some s) (seg pa (pa + pl)).
Proof.
  intros H1 H2 H3. unfold defport_m, default_port. pose proof (seg_len Y pa (pa + pl) ltac:(lia) H3) as L.
  destruct (pl =? 0) eqn:E; [apply Z.eqb_eq in E; subst pl; rewrite Z.add_0_r, seg_nil; reflexivity|]. apply Z.eqb_neq in E.
  replace (is_nil _) with false by (destruct (seg pa (pa + pl)); [cbn in L; lia|reflexivity]). cbv zeta. rewrite usub_seg by lia.
  change UriM.s_443 with (o2bs HapReq.s_443). change UriM.s_80 with (o2bs HapReq.s_80). change UriM.s_https with (o2bs s_https_sch). change UriM.s_http with (o2bs s_http_sch).
  rewrite !beqb_o2bs, !ieqb_o2bs. reflexivity.
Qed.
Lemma vmis_ok sa sl aa al ha hl : 0 <= sl -> 0 <= aa -> 0 <= al -> aa + al <= nb x -> 0 <= ha -> 0 <= hl -> ha + hl <= nb x ->
  vmis_m x (Some (sa, sl)) aa al ha hl = if mismatch_ok (seg sa (sa + sl)) (seg aa (aa + al)) (seg ha (ha + hl)) then 0 else -1.
Proof.
  intros H0 H1 H2 H3 H4 H5 H6. unfold vmis_m, mismatch_ok, sch_bytes. cbv zeta. rewrite (usub_seg sa sl H0).
  pose proof (port_ok aa al H1 H2 H3) as Pa. pose proof (port_ok ha hl H4 H5 H6) as Ph.
  destruct (port_m x aa al) as [[upa upl]|]; destruct (port_m x ha hl) as [[hpa hpl]|]; try (destruct Pa as (A1 & A2 & A3 & A4 & A5)); try (destruct Pa as (A4 & A5));
    try (destruct Ph as (B1 & B2 & B3 & B4 & B5)); try (destruct Ph as (B4 & B5)); rewrite A4, B4, ?A5, ?B5; try reflexivity;
    rewrite ?defport_ok by lia; rewrite !usub_seg, !ieqb_o2bs by lia;
    repeat (destruct (default_port _ _); cbn [negb]; try reflexivity); destruct (ieq2 _ _); reflexivity.
Qed.
End URI.
