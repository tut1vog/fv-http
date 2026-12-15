(** * Small callees: [islower], [http_harden_fn] *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Ltac fn_enter Hk :=
  enter_raw;
  let Hm := fresh "Hm" in
  lazymatch goal with
  | |- reaches (State _ _ _ _ _ ?m0) _ => assert (Hm : minv m0 (fun _ _ => False) [] m0) by (apply minv_init; exact I)
  end;
  lazymatch goal with
  | |- reaches (State _ _ _ _ ?le0 _) _ =>
      let L := le_pairs le0 in
      let HL := fresh "HL" in
      assert (HL : temps le0 L) by (apply temps_of_forall; repeat (apply Forall_cons; [reflexivity|]); apply Forall_nil);
      revert HL; generalize le0; let le := fresh "le" in intros le HL
  end;
  lazymatch goal with
  | |- reaches (State ?f _ _ _ _ _) _ =>
      let b := eval cbv [f fn_body] in (fn_body f) in change (fn_body f) with b
  end.

Definition islower_z (c : Z) : bool := (97 <=? c) && (c <=? 122).

Lemma islower_spec k m c :
  is_call_cont k -> 0 <= c <= 255 ->
  reaches (Callstate (Internal f_islower) [Vint (Int.repr c)] k m)
    (fun S => exists m', S = Returnstate (Vint (if islower_z c then Int.one else Int.zero)) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk Hc. fn_enter Hk. repeat step. split_if; repeat step.
  all: intros _; exists m;
    (split; [rewrite (call_cont_is _ Hk) | apply Mem.unchanged_on_refl]);
    unfold islower_z; repeat match goal with |- context [?a <=? ?b] => destruct (Z.leb_spec a b) | |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
    simpl; try reflexivity; lia.
Qed.

Notation b_hdng := 97%positive.
Definition hdng_c (rules found fixed : int) : list cell :=
  [(Mint32, Vint rules); (Mint32, Vint found); (Mint32, Vint fixed)].

(** [http_harden(flag)]: (found, fixed, return value). *)
Definition harden (rules found fixed flag : int) : int * int * int :=
  if Int.eq (Int.and (Int.or rules (Int.not found)) flag) Int.zero then (found, fixed, Int.zero)
  else if Int.eq (Int.and rules flag) Int.zero then (Int.or found flag, fixed, Int.zero)
  else (Int.or found flag, Int.or fixed flag, Int.one).

Lemma harden_spec k m rules found fixed flag :
  is_call_cont k ->
  m |= seps [mb Writable b_hdng 0 (cmv (hdng_c rules found fixed))] ->
  reaches (Callstate (Internal f_http_harden_fn) [Vint flag] k m)
    (fun S => exists m', S = Returnstate (Vint (snd (harden rules found fixed flag))) k m' /\
       m' |= seps [mb Writable b_hdng 0 (cmv (let '(fo, fx, _) := harden rules found fixed flag in hdng_c rules fo fx))] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb Writable b_hdng 0 (cmv (hdng_c rules found fixed))]) b o) m m').
Proof.
  intros Hk H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb Writable b_hdng 0 (cmv (hdng_c rules found fixed))]) b o)
                 [mb Writable b_hdng 0 (cmv (hdng_c rules found fixed))] m) by (apply minv_init; exact H).
  setup_callee. repeat step. unfold harden.
  destruct (Int.eq (Int.and (Int.or rules (Int.not found)) flag) Int.zero) eqn:E1; cbn [negb]; repeat step.
  2: destruct (Int.eq (Int.and rules flag) Int.zero) eqn:E2; cbn [negb]; repeat step.
  all: intros Hm'; cbn [call_cont]; rewrite (call_cont_is _ Hk); destruct (minv_exit _ _ _ _ Hm') as [Hs Hu];
    eexists; split; [reflexivity|]; cbn [snd]; split; [exact Hs|eapply Mem.unchanged_on_implies; [exact Hu|]; simpl; tauto].
Qed.

(** ** [isteq] *)

Definition beqb (s t : list byte) : bool := if list_eq_dec Byte.eq_dec s t then true else false.

Lemma firstn_S_eq (s t : list byte) i :
  (i < length s)%nat -> (i < length t)%nat -> firstn i s = firstn i t ->
  nth i s Byte.zero = nth i t Byte.zero -> firstn (S i) s = firstn (S i) t.
Proof.
  intros H1 H2 H3 H4. rewrite (firstn_S_nth _ _ Byte.zero H1), (firstn_S_nth _ _ Byte.zero H2). rewrite H3, H4. reflexivity.
Qed.

Lemma isteq_spec k m b1 o1 b2 o2 sb1 so1 sb2 so2 (s t : list byte) p1 p2 q1 q2 :
  is_call_cont k ->
  m |= mb p1 b1 o1 (cmv (ist_cs sb1 so1 (Z.of_nat (length s)))) -> (8 | o1) ->
  m |= mb p2 b2 o2 (cmv (ist_cs sb2 so2 (Z.of_nat (length t)))) -> (8 | o2) ->
  m |= mb q1 sb1 so1 (map Byte s) ->
  m |= mb q2 sb2 so2 (map Byte t) ->
  reaches (Callstate (Internal f_isteq) [Vptr b1 (Ptrofs.repr o1); Vptr b2 (Ptrofs.repr o2)] k m)
    (fun S => exists m', S = Returnstate (Vint (Int.repr (if beqb s t then 1 else 0))) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk H1 A1 H2 A2 H3 H4.
  pose proof (mb_bounds _ _ _ _ _ H3) as [Bs1 Bs2]. rewrite length_map in Bs2.
  pose proof (mb_bounds _ _ _ _ _ H4) as [Bt1 Bt2]. rewrite length_map in Bt2.
  enter_raw.
  assert (Hm : minv m (fun _ _ => False) [] m) by (apply minv_init; exact I).
  repeat match goal with
  | A : Mem.alloc ?mm 0 ?sz = (?m', ?b), Hm : minv _ _ _ ?mm |- _ =>
      let Hf := fresh "Hfr" in let Hm' := fresh "Hm" in
      destruct (minv_alloc _ _ _ _ _ _ _ Hm A ltac:(rng)) as [Hm' Hf]; clear Hm A
  end.
  cbv [Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in Hm. rewrite !cmv_bytes_undef in Hm. cbv [repeat] in Hm.
  lazymatch goal with |- reaches (State _ _ _ _ ?le0 _) _ =>
    assert (HL : temps le0 [(_ist1, Vptr b1 (Ptrofs.repr o1)); (_ist2__1, Vptr b2 (Ptrofs.repr o2))])
      by (apply temps_of_forall; repeat (apply Forall_cons; [reflexivity|]); apply Forall_nil);
    revert HL; generalize le0; intros le HL
  end.
  lazymatch goal with |- reaches (State ?f _ _ _ _ _) _ =>
    let b := eval cbv [f fn_body] in (fn_body f) in change (fn_body f) with b end.
  run_to_loop. split_if.
  2: { repeat step. intros Hm'. cbn [call_cont]. rewrite call_cont_is by exact Hk. eexists. split.
       - unfold beqb. destruct (list_eq_dec Byte.eq_dec s t) as [E|E]; [|reflexivity].
         subst t. lia.
       - eapply minv_unch_all; exact Hm'. }
  run_to_loop.
  set (n := Z.of_nat (length s)) in *.
  assert (Hn : n = Z.of_nat (length t)) by exact e. clear e.
  clear HL.
  lazymatch goal with
  | |- reaches (State ?f ?st ?kk ?ee _ _) ?Q =>
      assert (LOOP : forall d i le' m', d = Z.to_nat (n - i) -> 0 <= i <= n ->
        minv m (fun _ _ => False)
          [mb Freeable b4 0 (cmv (ist_cs sb2 (so2 + i) n));
           mb Freeable b3 0 (cmv (ist_cs sb1 (so1 + i) (n - i)));
           mb Freeable b0 0 (cmv (ist_cs sb2 so2 n));
           mb Freeable b 0 (cmv (ist_cs sb1 so1 n))] m' ->
        firstn (Z.to_nat i) s = firstn (Z.to_nat i) t ->
        reaches (State f st kk ee le' m') Q)
  end.
  2: { eapply (LOOP _ 0); [reflexivity|lia| |reflexivity]. rewrite !Z.add_0_r, !Z.sub_0_r. rewrite <- Hn in Hm. exact Hm. }
  clear dependent le. clear Hm.
  intros d. induction d as [|d IH]; intros i le m' Ed Hi Hm Hpre;
    (assert (HL : temps le []) by (intros ? ? Hx; discriminate Hx)).
  - step. run_to_loop. split_if; [|lia].
    repeat step. intros Hm'. cbn [call_cont]. rewrite call_cont_is by exact Hk. eexists. split.
    + assert (Hi' : i = n) by lia. subst i.
      replace (Z.to_nat n) with (length s) in Hpre by lia.
      replace (length s) with (length t) in Hpre at 2 by lia.
      rewrite !firstn_all in Hpre. unfold beqb. destruct (list_eq_dec Byte.eq_dec s t); [reflexivity|contradiction].
    + eapply minv_unch_all; exact Hm'.
  - step. run_to_loop. split_if; [lia|]. run_to_loop.
    assert (Hlt : (Z.to_nat i < length s)%nat) by lia.
    split_if.
    + run_to_loop.
      lazymatch goal with H : minv _ _ _ ?mm |- reaches (State _ _ _ _ _ ?mm) _ =>
        replace (n - i - 1) with (n - (i + 1)) in H by lia;
        eapply (IH (i + 1)); [lia|lia|exact H|] end.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      apply firstn_S_eq; try lia; [exact Hpre|].
      rewrite <- (Byte.repr_signed (nth _ s _)), <- (Byte.repr_signed (nth _ t _)). f_equal. assumption.
    + repeat step. intros Hm'. cbn [call_cont]. rewrite call_cont_is by exact Hk. eexists. split.
      * unfold beqb. destruct (list_eq_dec Byte.eq_dec s t) as [E|E]; [|reflexivity].
        subst t. contradiction.
      * eapply minv_unch_all; exact Hm'.
Qed.

(** ** [find_http_meth] *)

Lemma call_form S0 k V (Q : mem -> Prop) :
  reaches S0 (fun S => exists m', S = Returnstate V k m' /\ Q m') ->
  reaches S0 (fun S => exists v m', S = Returnstate v k m' /\ (v = V /\ Q m')).
Proof.
  intros [S' [H1 (m' & -> & HQ)]]. exists (Returnstate V k m'). split; [exact H1|]. exists V, m'. auto.
Qed.

Lemma call_form2 S0 k (Q : val -> mem -> Prop) :
  reaches S0 (fun S => exists v m', S = Returnstate v k m' /\ Q v m') ->
  reaches S0 (fun S => exists v m', S = Returnstate v k m' /\ Q v m').
Proof. auto. Qed.

Lemma is_call_cont_kcall optid f e le k : is_call_cont (Kcall optid f e le k).
Proof. exact I. Qed.

Definition s2bytes (l : list Z) : list byte := map Byte.repr l.
Definition m_options := s2bytes [79;80;84;73;79;78;83].
Definition m_get := s2bytes [71;69;84].
Definition m_head := s2bytes [72;69;65;68].
Definition m_post := s2bytes [80;79;83;84].
Definition m_put := s2bytes [80;85;84].
Definition m_delete := s2bytes [68;69;76;69;84;69].
Definition m_trace := s2bytes [84;82;65;67;69].
Definition m_connect := s2bytes [67;79;78;78;69;67;84].

(** [find_http_meth]: the enum value. *)
Definition fmeth (s : list byte) : Z :=
  if beqb s m_get then 1 else if beqb s m_put then 4 else if beqb s m_head then 2
  else if beqb s m_post then 3 else if beqb s m_trace then 6 else if beqb s m_delete then 5
  else if beqb s m_connect then 7 else if beqb s m_options then 0 else 8.

Notation b_km := 95%positive.
Definition km_tab : list (block * list byte) :=
  [(20%positive, m_options); (36%positive, m_get); (27%positive, m_head); (29%positive, m_post);
   (32%positive, m_put); (23%positive, m_delete); (41%positive, m_trace); (39%positive, m_connect)].
Definition km_cells : list cell :=
  flat_map (fun '(b, s) => ist_cs b 0 (Z.of_nat (length s))) km_tab.
Definition lit_regions : list massert :=
  map (fun '(b, s) => mb Readable b 0 (map Byte s ++ [Byte Byte.zero])) km_tab.

Lemma km_fact m i b str :
  m |= mb Readable b_km 0 (cmv km_cells) -> nth_error km_tab i = Some (b, str) ->
  m |= mb Readable b_km (16 * Z.of_nat i) (cmv (ist_cs b 0 (Z.of_nat (length str)))).
Proof.
  intros H E.
  assert (Hi : (i < 8)%nat) by (change 8%nat with (length km_tab); apply nth_error_Some; rewrite E; discriminate).
  assert (Hs : km_cells = firstn (2 * i) km_cells ++ firstn 2 (skipn (2 * i) km_cells) ++ skipn (2 * i + 2) km_cells).
  { do 8 (destruct i as [|i]; [reflexivity|]). lia. }
  rewrite Hs, !cmv_app in H. apply mb_sub in H.
  do 8 (destruct i as [|i]; [simpl in E; inversion E; subst; exact H|]). lia.
Qed.

Lemma lit_fact m b str :
  m |= seps lit_regions -> In (b, str) km_tab -> m |= mb Readable b 0 (map Byte str).
Proof.
  intros H Hin. unfold lit_regions in H.
  apply in_split in Hin. destruct Hin as (l1 & l2 & E). rewrite E in H. rewrite map_app in H. simpl in H.
  apply seps_app in H. destruct H as (_ & H & _). apply sep_proj1 in H.
  pose proof (mb_sub m Readable b 0 [] (map Byte str) [Byte Byte.zero]) as S. simpl in S.
  apply S. exact H.
Qed.

Ltac isteq_call s Hs Hkm Hlit idx bl str :=
  repeat (lazymatch goal with |- reaches (State _ (Scall _ _ _) _ _ _ _) _ => fail | _ => step end);
  lazymatch goal with Hm : minv ?m0 _ ?R ?mm, HL : temps ?le _ |- reaches (State _ _ _ _ ?le ?mm) _ =>
  eapply r_call_spec with (fd := Internal f_isteq);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ vnorm; apply call_form;
      eapply (isteq_spec _ _ _ _ _ _ _ _ bl 0 s str);
      [ exact I
      | exact (seps_nth _ _ 1 _ (minv_seps _ _ _ _ Hm) eq_refl)
      | exists 0; reflexivity
      | apply (minv_transport _ _ _ _ _ Hm (km_fact _ idx bl str Hkm eq_refl)); intros; tauto
      | exists (2 * Z.of_nat idx); reflexivity
      | apply (minv_transport _ _ _ _ _ Hm Hs); intros; tauto
      | apply (minv_transport _ _ _ _ _ Hm (lit_fact _ bl str Hlit ltac:(simpl; tauto))); intros; tauto ]
  | let v := fresh "v" in let m' := fresh "m" in let Hu := fresh "Hu" in let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [-> Hu] le' HL'; cbn [opt_upd] in HL';
    let Hm' := fresh "Hm" in pose proof (minv_ro _ _ _ _ _ Hm Hu) as Hm'; clear Hm Hu HL ]
  end.

Ltac fin_ro Hk :=
  let Hm' := fresh "Hm'" in
  intros Hm'; cbn [call_cont]; rewrite (call_cont_is _ Hk); eexists; split; [reflexivity | eapply minv_unch_all; exact Hm'].

Lemma find_http_meth_spec k m bb o s q :
  is_call_cont k ->
  m |= mb q bb o (map Byte s) -> Z.of_nat (length s) <= Int.max_signed ->
  m |= seps (mb Readable b_km 0 (cmv km_cells) :: lit_regions) ->
  reaches (Callstate (Internal f_find_http_meth) [Vptr bb (Ptrofs.repr o); Vint (Int.repr (Z.of_nat (length s)))] k m)
    (fun S => exists m', S = Returnstate (Vint (Int.repr (fmeth s))) k m' /\ Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk Hs Hl Hg.
  pose proof (mb_bounds _ _ _ _ _ Hs) as [B1 B2]. rewrite length_map in B2.
  enter_raw.
  assert (Hm : minv m (fun _ _ => False) [] m) by (apply minv_init; exact I).
  repeat match goal with
  | A : Mem.alloc ?mm 0 ?sz = (?m', ?b), Hm : minv _ _ _ ?mm |- _ =>
      let Hf := fresh "Hfr" in let Hm' := fresh "Hm" in
      destruct (minv_alloc _ _ _ _ _ _ _ Hm A ltac:(rng)) as [Hm' Hf]; clear Hm A
  end.
  cbv [Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in Hm. rewrite !cmv_bytes_undef in Hm. cbv [repeat] in Hm.
  lazymatch goal with |- reaches (State _ _ _ _ ?le0 _) _ =>
    let L := le_pairs le0 in
    assert (HL : temps le0 L) by (apply temps_of_forall; repeat (apply Forall_cons; [reflexivity|]); apply Forall_nil);
    revert HL; generalize le0; intros le HL
  end.
  lazymatch goal with |- reaches (State ?f _ _ _ _ _) _ =>
    let b := eval cbv [f fn_body] in (fn_body f) in change (fn_body f) with b end.
  step. step.
  eapply r_call_spec with (fd := Internal f_ist2); [exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ].
  - vnorm. eapply ist2_spec with (p := Freeable).
    7: { lazymatch goal with Hm : minv _ _ ?L _ |- _ =>
           pose proof (seps_nth _ _ 0 _ (minv_seps _ _ _ _ Hm) eq_refl) as HX end.
         simpl. split; [exact HX|split; [exact I|]]. intros ? ? ? []. }
    all: first [exact I | apply perm_F_any | reflexivity | exists 0; reflexivity]. 
  - intros v m' [HW Hu] le' HL'. cbn [opt_upd] in HL'.
    lazymatch goal with Hm : minv _ _ (?X :: ?F) _ |- _ =>
      pose proof (minv_after_call _ _ _ _ _ [X] _ F Hm (Permutation_refl _) HW
                    ltac:(apply fp_eqv_cons; [apply fp_mb; reflexivity|apply fp_eqv_nil]) Hu
                    ltac:(intros b' o' [[-> _]|[]] Hv; contradiction)) as Hm2; clear Hm end.
    cbn [app] in Hm2. clear HW Hu HL.
    assert (Hkm : m |= mb Readable b_km 0 (cmv km_cells)) by exact (sep_proj1 _ _ _ Hg).
    assert (Hlit : m |= seps lit_regions) by exact (sep_proj2 _ _ _ Hg).
    clear Hg.
    unfold fmeth.
    isteq_call s Hs Hkm Hlit 1%nat 36%positive m_get. destruct (beqb s m_get); repeat step; [fin_ro Hk|].
    isteq_call s Hs Hkm Hlit 4%nat 32%positive m_put. destruct (beqb s m_put); repeat step; [fin_ro Hk|].
    isteq_call s Hs Hkm Hlit 2%nat 27%positive m_head. destruct (beqb s m_head); repeat step; [fin_ro Hk|].
    isteq_call s Hs Hkm Hlit 3%nat 29%positive m_post. destruct (beqb s m_post); repeat step; [fin_ro Hk|].
    isteq_call s Hs Hkm Hlit 6%nat 41%positive m_trace. destruct (beqb s m_trace); repeat step; [fin_ro Hk|].
    isteq_call s Hs Hkm Hlit 5%nat 23%positive m_delete. destruct (beqb s m_delete); repeat step; [fin_ro Hk|].
    isteq_call s Hs Hkm Hlit 7%nat 39%positive m_connect. destruct (beqb s m_connect); repeat step; [fin_ro Hk|].
    isteq_call s Hs Hkm Hlit 0%nat 20%positive m_options. destruct (beqb s m_options); repeat step; fin_ro Hk.
Qed.
