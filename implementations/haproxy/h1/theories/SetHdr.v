(** * [http_set_hdr]: the two struct copies into a header-table slot

    The slot is raw memory (the unused tail of the caller's table), so the
    copies go through [Mem.storebytes] on a raw region ([r_copy_raw]). *)
From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run RqBase.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Section RAW.
Variable P : state -> Prop.

Lemma r_copy_raw f a1 a2 k e le m m0 fpw R b ofs b' ofs' i p o Lb j p' o' cs' kk' pre' mid' post' :
  eval_lvalue ge e le m a1 b ofs Full -> eval_expr ge e le m a2 (Vptr b' ofs') ->
  typeof a2 = typeof a1 -> access_mode (typeof a1) = By_copy ->
  minv m0 fpw R m -> nth_error R i = Some (mb p b o Lb) -> perm_order p Writable ->
  m |= mb p' b' o' (cmv cs') ->
  ofs' = Ptrofs.repr (o' + Z.of_nat kk') ->
  csplit cs' kk' (Z.to_nat (sizeof ge (typeof a1))) = Some (pre', mid', post') ->
  ofs = Ptrofs.repr (o + j) -> 0 <= j -> j + sizeof ge (typeof a1) <= Z.of_nat (length Lb) ->
  0 < sizeof ge (typeof a1) ->
  (alignof_blockcopy ge (typeof a1) | o' + Z.of_nat kk') ->
  (alignof_blockcopy ge (typeof a1) | o + j) ->
  b' <> b ->
  wr_ok m0 fpw b (o + j) (o + j + sizeof ge (typeof a1)) ->
  (forall m', minv m0 fpw (set_nth i (mb p b o (splice Lb (Z.to_nat j) (cmv mid'))) R) m' ->
              reaches (State f Sskip k e le m') P) ->
  reaches (State f (Sassign a1 a2) k e le m) P.
Proof.
  intros H1 H2 Ht Hacc Hm Hn Hp HX' -> Hs' -> Hj Hjl Hpos Ha1 Ha2 Hne Hw Hk.
  pose proof (seps_bounds _ _ _ _ _ _ _ (minv_seps _ _ _ _ Hm) Hn) as [Hlo Hhi].
  destruct HX' as (Hlo' & Hhi' & Hr').
  pose proof (csplit_ok _ _ _ _ _ _ Hs') as (E' & Hkk' & Hmid').
  assert (length (cmv cs') = (length (cmv pre') + length (cmv mid') + length (cmv post'))%nat)
    by (rewrite E', !cmv_app, !length_app; lia).
  assert (Hml : Z.of_nat (length (cmv mid')) = sizeof ge (typeof a1)) by (rewrite Hmid'; lia).
  destruct (minv_storebytes_raw _ _ _ _ _ _ _ _ _ (o + j) (cmv mid') Hm Hn Hp ltac:(lia) ltac:(lia)
              ltac:(rewrite Hml; exact Hw)) as [m' [Hst Hm']].
  replace (Z.to_nat (o + j - o)) with (Z.to_nat j) in Hm' by (f_equal; lia).
  assert (Hu1 : Ptrofs.unsigned (Ptrofs.repr (o + j)) = o + j)
    by (apply Ptrofs.unsigned_repr; unfold Ptrofs.max_unsigned; lia).
  assert (Hu2 : Ptrofs.unsigned (Ptrofs.repr (o' + Z.of_nat kk')) = o' + Z.of_nat kk')
    by (apply Ptrofs.unsigned_repr; unfold Ptrofs.max_unsigned; lia).
  eapply r_assign_copy; [exact H1|exact H2|exact Ht|exact Hacc| | | | | |apply Hk; exact Hm'];
  rewrite ?Hu1, ?Hu2.
  - exact Ha1.
  - exact Ha2.
  - left; exact Hne.
  - pose proof (rgp_loadbytes_at _ _ _ _ _ _ _ _ _ _ _ Hr' Hs' eq_refl) as HL.
    rewrite Z2Nat.id in HL by lia. idtac. exact HL.
  - match goal with |- context [Mem.storebytes] => idtac end. first [exact Hst | rewrite <- Hml; exact Hst].
Qed.

End RAW.

Lemma splice2 (L A B : list memval) :
  length L = 32%nat -> length A = 16%nat -> length B = 16%nat ->
  splice (splice L (Z.to_nat 0) A) (Z.to_nat 16) B = A ++ B.
Proof.
  intros HL HA HB. unfold splice. change (Z.to_nat 0) with 0%nat. change (Z.to_nat 16) with 16%nat.
  rewrite firstn_O, app_nil_l. cbn [Nat.add]. rewrite HA, HB.
  rewrite firstn_app, HA, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by lia.
  rewrite skipn_app, HA. rewrite skipn_all2 by lia. rewrite app_nil_l.
  rewrite skipn_skipn. rewrite skipn_all2 by lia. rewrite !app_nil_r. reflexivity.
Qed.

Ltac ne_tac :=
  first [ congruence
        | apply not_eq_sym;
          lazymatch goal with |- ?b' <> ?b =>
          lazymatch goal with HX : m_pred (mb _ b' _ _) ?m0, Hf : ~ Mem.valid_block ?m0 b |- _ =>
            eapply (fresh_ne _ _ _ _ _ _ HX); [first [simpl; lia | vm_compute; lia | lazymatch goal with H32 : length _ = 32%nat |- _ => rewrite H32; lia end] | exact Hf] end end ].

Lemma set_hdr_spec k m p hb ho L pn bn on pv bv ov nb no nl vb vo vl :
  is_call_cont k -> perm_order p Writable -> length L = 32%nat -> (8 | ho) -> (8 | on) -> (8 | ov) ->
  hb <> bn -> hb <> bv ->
  m |= seps [mb p hb ho L; mb pn bn on (cmv [(Mptr, Vptr nb no); (Mint64, Vlong nl)]); mb pv bv ov (cmv [(Mptr, Vptr vb vo); (Mint64, Vlong vl)])] ->
  reaches (Callstate (Internal f_http_set_hdr) [Vptr hb (Ptrofs.repr ho); Vptr bn (Ptrofs.repr on); Vptr bv (Ptrofs.repr ov)] k m)
    (fun S => exists m', S = Returnstate Vundef k m' /\
       m' |= seps [mb p hb ho (cmv [(Mptr, Vptr nb no); (Mint64, Vlong nl); (Mptr, Vptr vb vo); (Mint64, Vlong vl)])] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p hb ho L]) b o) m m').
Proof.
  intros Hk Hp HL32 Ah An Av Hn Hv H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb p hb ho L]) b o)
                 [mb p hb ho L; mb pn bn on (cmv [(Mptr, Vptr nb no); (Mint64, Vlong nl)]); mb pv bv ov (cmv [(Mptr, Vptr vb vo); (Mint64, Vlong vl)])] m)
    by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & (HX2 & _) & _) & _).
  setup_callee.
  repeat step.
  all: lazymatch goal with Hm : minv _ _ _ ?m |- reaches (State _ _ _ _ _ ?m) _ =>
  eapply r_copy_raw with (j := 0);
    [ evl | ev | reflexivity | reflexivity | exact Hm | find_index | solve_perm
    | lazymatch goal with |- m_pred (mb _ ?b _ _) _ => let F := fresh "HF" in mb_fact m b F; exact F end
    | solve_ofs | reflexivity | vnorm; f_equal; lia | lia | simpl_ge; rewrite HL32; simpl; lia | simpl_ge; lia
    | solve_align | solve_align | ne_tac | solve_wr | new_mem ] end.
  all: repeat step.
  all: lazymatch goal with Hm : minv _ _ _ ?m |- reaches (State _ _ _ _ _ ?m) _ =>
  eapply r_copy_raw with (j := 16);
    [ evl | ev | reflexivity | reflexivity | exact Hm | find_index | solve_perm
    | lazymatch goal with |- m_pred (mb _ ?b _ _) _ => let F := fresh "HF" in mb_fact m b F; exact F end
    | solve_ofs | reflexivity | vnorm; f_equal; lia | lia | simpl_ge; rewrite splice_length; [rewrite HL32; lia | rewrite HL32; rewrite cmv_length; vm_compute; lia] | simpl_ge; lia
    | solve_align | solve_align | ne_tac | solve_wr | new_mem ] end.
  all: repeat step.
  all: eapply r_skip_call_g; [exact Hk | eassumption | frees_tac].
  all: intros Hm'; cbv beta; destruct (minv_exit _ _ _ _ Hm') as [Hs Hu]; eexists; split; [reflexivity|]; split.
  - rewrite splice2 in Hs by (rewrite ?cmv_length; first [exact HL32 | reflexivity]).
    rewrite <- cmv_app in Hs. apply seps1. exact (sep_proj1 _ _ _ Hs).
  - eapply Mem.unchanged_on_implies; [exact Hu|]. simpl. tauto.
Qed.
