(** * [struct ist] helpers: [isteqi] *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

(** ** The [ist_lc] table *)

Definition init_byte (d : init_data) : Z := match d with Init_int8 n => Int.unsigned n | _ => 0 end.
Definition lc_mv : list memval := map (fun d => Byte (Byte.repr (init_byte d))) (gvar_init v_ist_lc).

Definition lcb (x : byte) : Z :=
  let u := Byte.unsigned x in if (65 <=? u) && (u <=? 90) then u + 32 else u.

Lemma lcb_range x : 0 <= lcb x <= 255.
Proof.
  unfold lcb. pose proof (Byte.unsigned_range x). change Byte.modulus with 256 in *.
  destruct ((65 <=? _) && (_ <=? 90)) eqn:E; [apply andb_true_iff in E; destruct E as [E1 E2]; lia|lia].
Qed.

Lemma lc_nth x : nth_error lc_mv (Z.to_nat (Byte.unsigned x)) = Some (Byte (Byte.repr (lcb x))).
Proof.
  pose proof (Byte.unsigned_range x) as R. change Byte.modulus with 256 in R.
  assert (H := zall_ok (fun u => match nth_error lc_mv (Z.to_nat u) with
                               | Some (Byte y) => Byte.eq y (Byte.repr (if (65 <=? u) && (u <=? 90) then u + 32 else u))
                               | _ => false end) 256 ltac:(vm_compute; reflexivity) (Byte.unsigned x) R).
  cbv beta in H. unfold lcb.
  destruct (nth_error lc_mv (Z.to_nat (Byte.unsigned x))) as [[| y |]|]; try discriminate H.
  apply Byte.same_if_eq in H. rewrite H. reflexivity.
Qed.

Ltac zfacts ::=
  repeat match goal with
  | |- context [lcb ?x] =>
      lazymatch goal with
      | _ : 0 <= lcb x <= 255 |- _ => fail
      | _ => pose proof (lcb_range x)
      end
  end.

Ltac solve_nth ::=
  first [ apply nth_error_map_Byte; zrng | reflexivity | apply lc_nth ].

(** ** [isteqi] *)

Fixpoint ieqb (s t : list byte) : bool :=
  match s, t with
  | a :: s', b :: t' => ((Byte.signed a =? Byte.signed b) || (lcb a =? lcb b)) && ieqb s' t'
  | [], [] => true
  | _, _ => false
  end.

Lemma ieqb_len s t : ieqb s t = true -> length s = length t.
Proof.
  revert t. induction s as [|a s IH]; intros [|b t] H; simpl in *; try discriminate; [reflexivity|].
  apply andb_true_iff in H. f_equal. apply IH. tauto.
Qed.

Definition ipair (a b : byte) : bool := (Byte.signed a =? Byte.signed b) || (lcb a =? lcb b).

Lemma ieqb_app a b c d : length a = length c -> ieqb (a ++ b) (c ++ d) = ieqb a c && ieqb b d.
Proof.
  revert c. induction a as [|x a IH]; intros [|y c] H; simpl in *; try discriminate; [reflexivity|].
  rewrite IH by congruence. apply andb_assoc.
Qed.

Lemma firstn_S_nth {A} (l : list A) i d : (i < length l)%nat -> firstn (S i) l = firstn i l ++ [nth i l d].
Proof.
  revert i. induction l as [|x l IH]; intros [|i] H; simpl in *; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

Lemma ieqb_step s t i : (i < length s)%nat -> length s = length t ->
  ieqb (firstn (S i) s) (firstn (S i) t) =
  ieqb (firstn i s) (firstn i t) && ipair (nth i s Byte.zero) (nth i t Byte.zero).
Proof.
  intros H1 H2. rewrite (firstn_S_nth s i Byte.zero), (firstn_S_nth t i Byte.zero) by lia.
  rewrite ieqb_app by (rewrite !length_firstn; lia). simpl. rewrite andb_true_r. reflexivity.
Qed.

Lemma ieqb_true_iff s t : ieqb s t = true <-> (length s = length t)%nat /\
  forall i, (i < length s)%nat -> ipair (nth i s Byte.zero) (nth i t Byte.zero) = true.
Proof.
  revert t. induction s as [|x s IH]; intros [|y t]; simpl; split; intros H; try discriminate;
    try (destruct H as [H _]; discriminate H).
  - split; [reflexivity|intros; lia].
  - reflexivity.
  - apply andb_true_iff in H. destruct H as [H1 H2]. apply IH in H2. destruct H2 as [H2 H3].
    split; [congruence|]. intros [|i] Hi; [exact H1|apply H3; lia].
  - destruct H as [H1 H2]. apply andb_true_iff. split; [apply (H2 0%nat); lia|].
    apply IH. split; [congruence|]. intros i Hi. apply (H2 (S i)). lia.
Qed.

Notation b_ist_lc := 93%positive.
Lemma fs_ist_lc : Genv.find_symbol ge _ist_lc = Some b_ist_lc.
Proof. vm_compute. reflexivity. Qed.

Notation ist_cs b o n := [(Mint64, Vptr b (Ptrofs.repr o)); (Mint64, Vlong (Int64.repr n))].

Lemma isteqi_spec k m b1 o1 b2 o2 sb1 so1 sb2 so2 (s t : list byte) p1 p2 q1 q2 pl :
  is_call_cont k ->
  m |= mb p1 b1 o1 (cmv (ist_cs sb1 so1 (Z.of_nat (length s)))) -> (8 | o1) ->
  m |= mb p2 b2 o2 (cmv (ist_cs sb2 so2 (Z.of_nat (length t)))) -> (8 | o2) ->
  m |= mb q1 sb1 so1 (map Byte s) ->
  m |= mb q2 sb2 so2 (map Byte t) ->
  m |= mb pl b_ist_lc 0 lc_mv ->
  reaches (Callstate (Internal f_isteqi) [Vptr b1 (Ptrofs.repr o1); Vptr b2 (Ptrofs.repr o2)] k m)
    (fun S => exists m', S = Returnstate (Vint (Int.repr (if ieqb s t then 1 else 0))) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk H1 A1 H2 A2 H3 H4 H5.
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
       - destruct (ieqb s t) eqn:E; [|reflexivity].
         exfalso. apply ieqb_len in E. lia.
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
        ieqb (firstn (Z.to_nat i) s) (firstn (Z.to_nat i) t) = true ->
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
      rewrite !firstn_all in Hpre. rewrite Hpre. reflexivity.
    + eapply minv_unch_all; exact Hm'.
  - step. run_to_loop. split_if; [lia|]. run_to_loop.
    assert (Hlt : (Z.to_nat i < length s)%nat) by lia.
    assert (Hpre' : forall b, ipair (nth (Z.to_nat i) s Byte.zero) (nth (Z.to_nat i) t Byte.zero) = b ->
              ieqb (firstn (Z.to_nat (i + 1)) s) (firstn (Z.to_nat (i + 1)) t) = b).
    { intros b' Hb. replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite ieqb_step by lia. rewrite Hpre, Hb. reflexivity. }
    split_if.
    + run_to_loop.
      lazymatch goal with H : minv _ _ _ ?mm |- reaches (State _ _ _ _ _ ?mm) _ =>
        replace (n - i - 1) with (n - (i + 1)) in H by lia;
        eapply (IH (i + 1)); [lia|lia|exact H|] end.
      apply Hpre'. unfold ipair. apply orb_true_intro; left; apply Z.eqb_eq; assumption.
    + run_to_loop. split_if.
      * run_to_loop.
        lazymatch goal with H : minv _ _ _ ?mm |- reaches (State _ _ _ _ _ ?mm) _ =>
          replace (n - i - 1) with (n - (i + 1)) in H by lia;
          eapply (IH (i + 1)); [lia|lia|exact H|] end.
        apply Hpre'. unfold ipair. apply orb_true_intro; right; apply Z.eqb_eq; assumption.
      * repeat step. intros Hm'. cbn [call_cont]. rewrite call_cont_is by exact Hk. eexists. split.
        -- destruct (ieqb s t) eqn:E; [|reflexivity]. exfalso.
           apply ieqb_true_iff in E. destruct E as [_ E]. specialize (E _ Hlt).
           unfold ipair in E. apply orb_true_iff in E. destruct E as [E|E]; apply Z.eqb_eq in E; contradiction.
        -- eapply minv_unch_all; exact Hm'.
Qed.

(** ** [ist2]: a structure returned through [__res] *)

Definition ist_fp (b : block) (o : Z) (cs : list cell) : list massert := [mb Writable b o (cmv cs)].



(** ** [ist2]: struct-returning constructor *)

Lemma ist2_spec k m p bres ores cs vp vl :
  is_call_cont k -> perm_order p Writable -> length (cmv cs) = 16%nat -> (8 | ores) ->
  (match vp with Vptr _ _ | Vlong _ => True | _ => False end) ->
  (match vl with Vlong _ => True | _ => False end) ->
  m |= seps [mb p bres ores (cmv cs)] ->
  reaches (Callstate (Internal f_ist2) [Vptr bres (Ptrofs.repr ores); vp; vl] k m)
    (fun S => exists v m', S = Returnstate v k m' /\
       m' |= seps [mb p bres ores (cmv [(Mptr, vp); (Mint64, vl)])] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p bres ores (cmv cs)]) b o) m m').
Proof.
  intros Hk Hp Hl Ha Hvp Hvl H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb p bres ores (cmv cs)]) b o)
                 [mb p bres ores (cmv cs)] m) by (apply minv_init; exact H).
  pose proof H as [HX0 _].
  destruct vl; try contradiction.
  destruct vp; try contradiction; setup_callee.
  all: repeat step. all: finish_ret Hk; split; [assumption|]; eapply Mem.unchanged_on_implies; [eassumption|]; simpl; tauto.
Qed.

(** ** Accessors: [istlen], [istptr], [isttest], [istend] *)

Definition ptr_like (v : val) : Prop := match v with Vptr _ _ | Vlong _ => True | _ => False end.

Ltac ist_enter0 :=
  enter_raw;
  let Hm := fresh "Hm" in
  lazymatch goal with A : Mem.alloc ?m0 _ _ = _ |- _ =>
    assert (Hm : minv m0 (fun _ _ => False) [] m0) by (apply minv_init; exact I) end;
  repeat match goal with
  | A : Mem.alloc ?mm 0 ?sz = (?m', ?b), Hm : minv _ _ _ ?mm |- _ =>
      let Hf := fresh "Hfr" in let Hm' := fresh "Hm" in
      destruct (minv_alloc _ _ _ _ _ _ _ Hm A ltac:(rng)) as [Hm' Hf]; clear Hm A
  end;
  match goal with Hm : minv _ _ _ _ |- _ =>
    cbv [Z.to_nat Pos.to_nat Pos.iter_op Nat.add] in Hm; rewrite ?cmv_bytes_undef in Hm; cbv [repeat] in Hm end;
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
  end;
  idtac.
Ltac ist_finish0 Hk :=
  let Hm' := fresh "Hm'" in
  intros Hm'; cbn [call_cont]; rewrite (call_cont_is _ Hk);
  eexists; split; [reflexivity | eapply minv_unch_all; exact Hm'].

Ltac ist_enter Hk := ist_enter0; repeat step; ist_finish0 Hk.

Lemma istlen_spec k m b o p vp n :
  is_call_cont k -> m |= mb p b o (cmv [(Mint64, vp); (Mint64, Vlong n)]) -> (8 | o) -> ptr_like vp ->
  reaches (Callstate (Internal f_istlen) [Vptr b (Ptrofs.repr o)] k m)
    (fun S => exists m', S = Returnstate (Vlong n) k m' /\ Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk H A Hv. destruct vp; try contradiction; ist_enter Hk.
Qed.

Lemma istptr_spec k m b o p vp n :
  is_call_cont k -> m |= mb p b o (cmv [(Mint64, vp); (Mint64, Vlong n)]) -> (8 | o) -> ptr_like vp ->
  reaches (Callstate (Internal f_istptr) [Vptr b (Ptrofs.repr o)] k m)
    (fun S => exists m', S = Returnstate vp k m' /\ Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk H A Hv. destruct vp; try contradiction; ist_enter Hk.
Qed.

Lemma isttest_null_spec k m b o p n :
  is_call_cont k -> m |= mb p b o (cmv [(Mint64, Vlong Int64.zero); (Mint64, Vlong n)]) -> (8 | o) ->
  reaches (Callstate (Internal f_isttest) [Vptr b (Ptrofs.repr o)] k m)
    (fun S => exists m', S = Returnstate (Vint Int.zero) k m' /\ Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk H A. ist_enter Hk.
Qed.

Lemma isttest_ptr_spec k m b o p n sb so q so0 l :
  is_call_cont k -> m |= mb p b o (cmv [(Mint64, Vptr sb (Ptrofs.repr so)); (Mint64, Vlong n)]) -> (8 | o) ->
  m |= mb q sb so0 l -> so0 <= so <= so0 + Z.of_nat (length l) -> (0 < length l)%nat ->
  reaches (Callstate (Internal f_isttest) [Vptr b (Ptrofs.repr o)] k m)
    (fun S => exists m', S = Returnstate (Vint Int.one) k m' /\ Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk H A H2 R R0. destruct (mb_bounds _ _ _ _ _ H2) as [B1 B2]. ist_enter Hk.
Qed.

Lemma istend_spec k m b o p sb so n :
  is_call_cont k -> m |= mb p b o (cmv [(Mint64, Vptr sb (Ptrofs.repr so)); (Mint64, Vlong (Int64.repr n))]) -> (8 | o) ->
  0 <= so -> 0 <= n -> so + n < Ptrofs.modulus ->
  reaches (Callstate (Internal f_istend) [Vptr b (Ptrofs.repr o)] k m)
    (fun S => exists m', S = Returnstate (Vptr sb (Ptrofs.repr (so + n))) k m' /\ Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk H A R1 R2 R3. ist_enter Hk.
Qed.
