(** * IV103-IV106: runs of the label machine, and how they end

    - [lstep_ext]: the checks at [http_msg_last_lf] read inside the
      consumed octets only; [HW_own] and [TW_own]
      (MachStage.v): a whole run that ends in
      [FDone] at [p] is the same whatever follows the first [p] octets.
    - [HW_det], [TW_det] (MachStage.v): two bounds on the number of transitions give the same
      result, when both give one.
    - [lstep_done], [HW_good], [TW_good]: a finished run has consumed at least one octet and no
      more than there are, and leaves the state, the flags and the length
      as the body stages expect them.
    - [HW_total], [TW_total] (MachStage.v): with enough transitions a run ends in one of the four
      exits.  This is about the machine for a request of this configuration, not about the
      termination of the C function.

    The trailer section is the same machine from [http_msg_hdr_first],
    with another ending ([tlast]), read from the C code and not proved
    against it: H8e covers the request ([h1m->state] is not
    [H1_MSG_TRAILERS] there, and [H1_MF_HDRS_ONLY] is off).

    Of the parsers of field values, which are parameters, the last two
    points use [ccs_bits]: which bits of [h1m->flags] each may change.
    The C contracts do not say it, as they are about any [ccs]; it is read
    from the C code (H8k1). *)
From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Lib Ist Callee Mach RqBase RqRun MachH MachC HdBase HdCBase HdC UriM UriFn2 MachL LastTac HdRunM MachExt.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The URI helpers on a prefix *)
Section URIX.
Variables (c a : list byte).

Lemma sch_span_app f i e : 0 <= i -> e <= nb c -> sch_span (c ++ a) f i e = sch_span c f i e.
Proof.
  revert i. induction f as [|f IH]; intros i H1 H2; cbn [sch_span]; [reflexivity|].
  destruct (i <? e) eqn:E; cbn [andb]; [|reflexivity]. apply Z.ltb_lt in E. rewrite ub_app by lia.
  destruct (_ || _); [apply IH; lia|reflexivity].
Qed.
Lemma scheme_app u n : 0 <= u < nb c -> u + n <= nb c -> scheme_m (c ++ a) u n = scheme_m c u n.
Proof.
  intros H1 H2. unfold scheme_m. rewrite ub_app by lia. destruct (isalpha_z _); [|reflexivity].
  rewrite sch_span_app by lia. pose proof (sch_span_ge c (Z.to_nat n) (u + 1) (u + n)) as G.
  set (p := sch_span c _ _ _) in *. cbv zeta.
  destruct (p <? u + n) eqn:E1; cbn [andb]; [|reflexivity]. apply Z.ltb_lt in E1. rewrite (ub_app c a p) by lia.
  destruct (ub c p =? 58); cbn [andb]; [|reflexivity].
  destruct (p + 1 <? u + n) eqn:E2; cbn [andb]; [|reflexivity]. apply Z.ltb_lt in E2. rewrite (ub_app c a (p + 1)) by lia.
  destruct (ub c (p + 1) =? 47); cbn [andb]; [|reflexivity].
  destruct (p + 2 <? u + n) eqn:E3; cbn [andb]; [|reflexivity]. apply Z.ltb_lt in E3. rewrite (ub_app c a (p + 2)) by lia. reflexivity.
Qed.
Lemma auth_scan_app f i e st : 0 <= i -> e <= nb c -> auth_scan (c ++ a) f i e st = auth_scan c f i e st.
Proof.
  revert i st. induction f as [|f IH]; intros i st H1 H2; cbn [auth_scan]; [reflexivity|].
  destruct (i <? e) eqn:E; cbn [andb]; [|reflexivity]. apply Z.ltb_lt in E. rewrite ub_app by lia.
  destruct (negb _); [apply IH; lia|reflexivity].
Qed.
Lemma auth_app u n : 0 <= u -> u + n <= nb c -> auth_m (c ++ a) u n = auth_m c u n.
Proof. intros. unfold auth_m. rewrite auth_scan_app by lia. reflexivity. Qed.
Lemma auth_rng u n x l : 0 <= n -> auth_m c u n = (x, l) -> u <= x /\ 0 <= l /\ x + l <= u + n.
Proof.
  intros Hn. unfold auth_m. destruct (auth_scan c (Z.to_nat n) u (u + n) u) as [st p] eqn:E. intros [= <- <-].
  apply auth_scan_range in E; lia.
Qed.
Lemma nd_back_app f st p : 0 <= st -> p <= nb c -> nd_back (c ++ a) f st p = nd_back c f st p.
Proof.
  revert p. induction f as [|f IH]; intros p H1 H2; cbn [nd_back]; [reflexivity|].
  destruct (st <? p) eqn:E; [|reflexivity]. apply Z.ltb_lt in E. rewrite ub_app by lia. destruct (isdigit_z _); [apply IH; lia|reflexivity].
Qed.
Lemma port_app x l : 0 <= x -> 0 <= l -> x + l <= nb c -> port_m (c ++ a) x l = port_m c x l.
Proof.
  intros H1 H2 H3. unfold port_m. destruct (Z.eqb_spec l 0); [reflexivity|]. rewrite nd_back_app by lia.
  assert (R : x <= nd_back c (Z.to_nat l) x (x + l) <= x + l) by (apply nd_back_range; lia).
  assert (R2 : nd_back c (Z.to_nat l) x (x + l) <= x + l - 1).
  { replace (Z.to_nat l) with (S (Z.to_nat (l - 1))) by lia. apply nd_back_lt. lia. }
  cbv zeta. rewrite ub_app by lia. reflexivity.
Qed.

Definition okr (o : option (Z * Z)) : Prop := match o with Some (x, l) => 0 <= x /\ 0 <= l /\ x + l <= nb c | None => True end.

Lemma sch_bytes_app o : okr o -> sch_bytes (c ++ a) o = sch_bytes c o.
Proof. destruct o as [[x l]|]; [|reflexivity]. intros (A & B & D). cbn. rewrite usub_app by assumption. reflexivity. Qed.
Lemma defport_app sch x l : 0 <= x -> 0 <= l -> x + l <= nb c -> defport_m (c ++ a) sch x l = defport_m c sch x l.
Proof. intros. unfold defport_m. rewrite usub_app by assumption. reflexivity. Qed.

Lemma vconn_app sch aa al host : 0 <= aa -> 0 <= al -> aa + al <= nb c -> okr host ->
  vconn_m (c ++ a) sch aa al host = vconn_m c sch aa al host.
Proof.
  intros H1 H2 H3 Hh. unfold vconn_m. destruct sch; [reflexivity|]. rewrite port_app by assumption. cbv zeta.
  destruct (plen _ =? 0) eqn:E0; [reflexivity|]. destruct (al - _ =? 0); [reflexivity|]. destruct host as [[ha hln]|]; [|reflexivity].
  destruct Hh as (K1 & K2 & K3). rewrite (port_app ha hln) by assumption.
  destruct (port_m c aa al) as [[pa pl]|] eqn:P1; [|discriminate E0].
  pose proof (port_m_range _ _ _ _ _ H2 P1).
  destruct (port_m c ha hln) as [[qa ql]|] eqn:P2; cbn [plen]; [pose proof (port_m_range _ _ _ _ _ K2 P2)|];
    rewrite ?(usub_app c a) by lia; rewrite ?defport_app by lia; reflexivity.
Qed.
Lemma vmis_app sch aa al ha hln : okr sch -> 0 <= aa -> 0 <= al -> aa + al <= nb c -> 0 <= ha -> 0 <= hln -> ha + hln <= nb c ->
  vmis_m (c ++ a) sch aa al ha hln = vmis_m c sch aa al ha hln.
Proof.
  intros Hs H1 H2 H3 K1 K2 K3. unfold vmis_m. destruct sch as [q|] eqn:Eq; [|reflexivity]. rewrite <- Eq in *.
  rewrite sch_bytes_app by exact Hs. rewrite !port_app by assumption. cbv zeta.
  destruct (port_m c aa al) as [[pa pl]|] eqn:P1; [pose proof (port_m_range _ _ _ _ _ H2 P1)|];
  (destruct (port_m c ha hln) as [[qa ql]|] eqn:P2; [pose proof (port_m_range _ _ _ _ _ K2 P2)|]);
    rewrite ?(usub_app c a) by lia; rewrite ?defport_app by lia; reflexivity.
Qed.
End URIX.

(** ** [http_msg_last_lf] *)
Section LF.
Variables (cc : ccs) (rules hnum : int) (l : sls).

Lemma lstep_ext c a s : 0 <= hpi s < nb c -> 0 <= up l < nb c -> 0 <= ul l -> up l + ul l <= nb c -> hvals c s ->
  lstep cc rules hnum l (c ++ a) s = lstep cc rules hnum l c s.
Proof.
  intros Hp Hu1 Hu2 Hu3 HV. unfold lstep. rewrite !(nth_pre c a) by lia. cbv zeta.
  destruct (negb _); [reflexivity|]. destruct (_ <=? _); [reflexivity|]. destruct (iand _ _); [reflexivity|].
  destruct (ul l =? 0); [reflexivity|]. destruct (_ =? 42); [reflexivity|]. destruct (_ =? 47); [reflexivity|].
  rewrite scheme_app by lia.
  assert (Ho : okr c (host_of (hset_pi s (hpi s + 1)))).
  { unfold host_of. cbn [hidx hl hset_pi]. destruct (hidx s =? -1); [exact I|].
    destruct (nth _ _ _) as [[[np nl] hp] hln] eqn:En. exact (hval_nth _ _ _ _ _ _ _ HV En). }
  set (s1 := hset_pi s (hpi s + 1)) in *.
  destruct (scheme_m c (up l) (ul l)) as [[sa k]|] eqn:Es.
  - destruct (scheme_m_range _ _ _ _ _ Es) as (-> & Hk). rewrite (auth_app c a) by lia.
    destruct (auth_m c (up l + k) (ul l - k)) as [aa al] eqn:Ea. destruct (auth_rng c (up l + k) (ul l - k) aa al ltac:(lia) Ea) as (A1 & A2 & A3).
    unfold lsub. rewrite !(csub_app c a) by lia. rewrite !port_app by lia.
    destruct (auth_c cc _); [reflexivity|]. destruct (_ =? 7); [reflexivity|]. destruct (_ && _); [reflexivity|].
    assert (Hsk : okr c (Some (up l, k))) by (cbn; lia).
    assert (Er : (match host_of s1 with Some (ha, hln) => if ieqb (MachC.sub c aa al) (MachC.sub (c ++ a) ha hln) then 0 else vmis_m (c ++ a) (Some (up l, k)) aa al ha hln | None => 0 end)
       = (match host_of s1 with Some (ha, hln) => if ieqb (MachC.sub c aa al) (MachC.sub c ha hln) then 0 else vmis_m c (Some (up l, k)) aa al ha hln | None => 0 end)).
    { destruct (host_of s1) as [[ha hln]|]; [|reflexivity]. destruct Ho as (K1 & K2 & K3). rewrite csub_app by lia. rewrite vmis_app by (try exact Hsk; lia). reflexivity. }
    rewrite Er. destruct (_ <? 0); [reflexivity|]. unfold ladd. rewrite port_app, sch_bytes_app by (try exact Hsk; lia).
    destruct (port_m c aa al) as [[pa pl]|] eqn:P; [|reflexivity]. pose proof (port_m_range _ _ _ _ _ A2 P). rewrite defport_app by lia. reflexivity.
  - rewrite (auth_app c a) by lia. destruct (auth_m c (up l) (ul l)) as [aa al] eqn:Ea. destruct (auth_rng c (up l) (ul l) aa al ltac:(lia) Ea) as (A1 & A2 & A3).
    unfold lsub. rewrite !(csub_app c a) by lia. destruct (auth_c cc _); [reflexivity|]. destruct (negb _); [reflexivity|].
    rewrite vconn_app by (try exact Ho; lia). destruct (vconn_m c None aa al (host_of s1)) as [ret host'].
    destruct (_ <? 0); [reflexivity|]. unfold ladd. rewrite port_app by lia.
    destruct (port_m c aa al) as [[pa pl]|] eqn:P; [|reflexivity]. pose proof (port_m_range _ _ _ _ _ A2 P). cbn [sch_bytes]. rewrite defport_app by lia. reflexivity.
Qed.

(** The trailer section's ending: the C code from [http_msg_last_lf] with
    [H1_MF_HDRS_ONLY], by reading.  The checks of the request target are
    skipped; those of Transfer-Encoding are not. *)
Definition tlast (x : list byte) (s : hs) : lres :=
  if negb (Byte.signed (nth (Z.to_nat (hpi s)) x Byte.zero) =? 10) then LOut HInvalid (hset_st s 25)
  else
    let s := hset_pi s (hpi s + 1) in
    if Int.unsigned hnum <=? hhc s then LOut HFull (hset_st s 25)
    else ltail rules (hset_hc s (hhc s + 1)) (map EBuf (hl s) ++ [ETerm (hsol s)]).

Lemma tlast_ext c a s : 0 <= hpi s < nb c -> tlast (c ++ a) s = tlast c s.
Proof. intros H. unfold tlast. rewrite nth_pre by exact H. reflexivity. Qed.

(** *** What a finished run leaves *)

(** A step to [LDone] that keeps position, flags and length, up to
    [H1_MF_CONN_CLO]. *)
Definition ldone (s : hs) (r : lres) : Prop :=
  match r with
  | LDone st s' _ => hpi s' = hpi s /\ hcl s' = hcl s /\ hbl s' = hbl s /\
      (hflags s' = hflags s \/ hflags s' = Int.or (hflags s) (Int.repr 32)) /\
      ((st = 26 /\ iand (hflags s) 512 = true /\ iand (hflags s') 1 = false /\ iand (hflags s') 2 = true) \/
       (st = 27 /\ iand (hflags s) 512 = false /\ hflags s' = hflags s))
  | _ => True
  end.

Lemma iand_or32_1 f : iand (Int.or f (Int.repr 32)) 1 = iand f 1.
Proof. unfold iand. rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut _ f). change (Int.and (Int.repr 1) (Int.repr 32)) with Int.zero. rewrite Int.or_zero. reflexivity. Qed.

Lemma ltail_done s tbl : ldone s (ltail rules s tbl).
Proof.
  unfold ltail, hharden. cbv zeta. destruct (iand (hflags s) 512) eqn:E5; [|cbn; auto 10].
  destruct (iand (hflags s) 1) eqn:E1.
  - destruct (harden _ _ _ _) as [[fo fx] r]. destruct (negb _); exact I.
  - destruct (iand (hflags s) 16); (match goal with |- context [if iand ?f 2 then _ else _] => destruct (iand f 2) eqn:E2 end); try exact I; cbn; rewrite ?iand_or32_1; auto 12.
Qed.

Lemma ladd_done x sch aa al s ret tbl : ldone s (ladd rules hnum x sch aa al s ret tbl).
Proof.
  unfold ladd. destruct (_ && _ && _); [destruct (_ <=? _); [exact I|]|]; cbv zeta;
    match goal with |- ldone _ (ltail _ ?s1 ?t) => pose proof (ltail_done s1 t) as H; destruct (ltail rules s1 t); exact H end.
Qed.

Lemma ldone_same s s1 r : hpi s1 = hpi s -> hcl s1 = hcl s -> hbl s1 = hbl s -> hflags s1 = hflags s -> ldone s1 r -> ldone s r.
Proof. intros A B D E. destruct r; auto. cbn. rewrite A, B, D, E. auto. Qed.

Lemma lstep_done x s st s' tbl : lstep cc rules hnum l x s = LDone st s' tbl ->
  ldone (hset_pi s (hpi s + 1)) (LDone st s' tbl) /\ Byte.signed (nth (Z.to_nat (hpi s)) x Byte.zero) = 10.
Proof.
  unfold lstep. cbv zeta. destruct (_ =? 10) eqn:E; [|discriminate]. apply Z.eqb_eq in E. cbn [negb].
  destruct (_ <=? _); [discriminate|]. destruct (iand _ _); [discriminate|]. intros H. split; [|exact E]. rewrite <- H. clear H.
  repeat match goal with
  | |- ldone _ (ltail _ ?s1 ?t) => apply (ldone_same _ s1); [reflexivity..|apply ltail_done]
  | |- ldone _ (ladd _ _ _ _ _ _ ?s1 _ _) => apply (ldone_same _ s1);
      [repeat match goal with |- context [match ?o with Some _ => _ | None => _ end] => destruct o as [[? ?]|] end; reflexivity..|apply ladd_done]
  | |- ldone _ (LOut _ _) => exact I
  | |- ldone _ (if ?c then _ else _) => destruct c
  | |- ldone _ (match ?t with _ => _ end) => destruct t
  | |- ldone _ (let '(_, _) := ?t in _) => destruct t
  end.
Qed.
Lemma tlast_done x s st s' tbl : tlast x s = LDone st s' tbl ->
  ldone (hset_pi s (hpi s + 1)) (LDone st s' tbl) /\ Byte.signed (nth (Z.to_nat (hpi s)) x Byte.zero) = 10.
Proof.
  unfold tlast. cbv zeta. destruct (_ =? 10) eqn:E; [|discriminate]. apply Z.eqb_eq in E. cbn [negb].
  destruct (_ <=? _); [discriminate|]. intros H. split; [|exact E]. rewrite <- H.
  match goal with |- ldone _ (ltail _ ?s1 ?t) => apply (ldone_same _ s1); [reflexivity..|apply ltail_done] end.
Qed.

(** *** When it gives no result *)
Hypothesis Hr11 : iand rules 2048 = true.

Lemma harden_r fo fx k : iand rules k = true -> snd (harden rules fo fx (Int.repr k)) = Int.one.
Proof.
  unfold iand, harden. intros H. apply negb_true_iff in H. pose proof (Int.eq_spec (Int.and rules (Int.repr k)) Int.zero) as K. rewrite H in K.
  destruct (Int.eq (Int.and (Int.or rules (Int.not fo)) (Int.repr k)) Int.zero) eqn:E; [|rewrite H; reflexivity].
  exfalso. apply K. pose proof (Int.eq_spec (Int.and (Int.or rules (Int.not fo)) (Int.repr k)) Int.zero) as Z. rewrite E in Z.
  rewrite Int.and_commut, Int.and_or_distrib in Z.
  apply Int.same_bits_eq. intros i Hi. pose proof (f_equal (fun z => Int.testbit z i) Z) as T. cbv beta in T.
  rewrite Int.bits_or, Int.bits_zero in T by exact Hi. apply orb_false_iff in T. rewrite Int.and_commut, (proj1 T), Int.bits_zero. reflexivity.
Qed.

Lemma ltail_res s tbl : ltail rules s tbl <> LUnsup.
Proof.
  unfold ltail, hharden. cbv zeta. destruct (iand (hflags s) 512); [|discriminate]. destruct (iand (hflags s) 1).
  - pose proof (harden_r (hfound s) (hfixed s) 2048 Hr11) as H. destruct (harden _ _ _ _) as [[fo fx] r]. cbn [snd] in H. subst r. discriminate.
  - destruct (iand _ 2); discriminate.
Qed.
Lemma ladd_res x sch aa al s ret tbl : ladd rules hnum x sch aa al s ret tbl <> LUnsup.
Proof. unfold ladd. destruct (_ && _ && _); [destruct (_ <=? _); [discriminate|]|]; apply ltail_res. Qed.
Lemma lstep_res x s : iand (hflags s) 2052 = false -> lstep cc rules hnum l x s <> LUnsup.
Proof.
  intros Hf. unfold lstep. cbv zeta. destruct (negb _); [discriminate|]. destruct (_ <=? _); [discriminate|].
  change (hflags (hset_pi s (hpi s + 1))) with (hflags s). rewrite Hf.
  repeat match goal with
  | |- ltail _ _ _ <> _ => apply ltail_res
  | |- ladd _ _ _ _ _ _ _ _ _ <> _ => apply ladd_res
  | |- LOut _ _ <> _ => discriminate
  | |- (if ?c then _ else _) <> _ => destruct c
  | |- (match ?t with _ => _ end) <> _ => destruct t
  end.
Qed.
Lemma tlast_res x s : tlast x s <> LUnsup.
Proof. unfold tlast. cbv zeta. destruct (negb _); [discriminate|]. destruct (_ <=? _); [discriminate|]. apply ltail_res. Qed.

Lemma ltail_out s tbl L s' : ltail rules s tbl = LOut L s' -> L = HInvalid \/ L = HFull.
Proof.
  unfold ltail, hharden. cbv zeta. destruct (iand (hflags s) 512); [|discriminate]. destruct (iand (hflags s) 1).
  - destruct (harden _ _ _ _) as [[fo fx] r]. destruct (negb _); [intros [= <- _]; auto|discriminate].
  - destruct (iand _ 2); [discriminate|intros [= <- _]; auto].
Qed.
Lemma ladd_out x sch aa al s ret tbl L s' : ladd rules hnum x sch aa al s ret tbl = LOut L s' -> L = HInvalid \/ L = HFull.
Proof. unfold ladd. destruct (_ && _ && _); [destruct (_ <=? _); [intros [= <- _]; auto|]|]; apply ltail_out. Qed.
Lemma lstep_out x s L s' : lstep cc rules hnum l x s = LOut L s' -> L = HInvalid \/ L = HFull.
Proof.
  unfold lstep. cbv zeta.
  repeat match goal with
  | |- ltail _ _ _ = _ -> _ => apply ltail_out
  | |- ladd _ _ _ _ _ _ _ _ _ = _ -> _ => apply ladd_out
  | |- LOut _ _ = _ -> _ => intros [= <- _]; auto
  | |- LUnsup = _ -> _ => discriminate
  | |- (if ?c then _ else _) = _ -> _ => destruct c
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t
  end.
Qed.
Lemma tlast_out x s L s' : tlast x s = LOut L s' -> L = HInvalid \/ L = HFull.
Proof.
  unfold tlast. cbv zeta. destruct (negb _); [intros [= <- _]; auto|]. destruct (_ <=? _); [intros [= <- _]; auto|]. apply ltail_out.
Qed.
End LF.
