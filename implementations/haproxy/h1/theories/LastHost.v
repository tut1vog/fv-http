(** * [http_msg_last_lf]: the Host header's value in the table

    [host = hdr[host_idx].v] (a struct copy into a local) and
    [&hdr[host_idx].v] handed to [h1_validate_connect_authority], which
    may shorten its length: the table region split around that value
    and put back together. *)
From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach MachH Lbl RqBase HdBase MachC HdCBase SetHdr HdC HdC2 UriM UriFn MachL.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Lemma hdrs_split bb so (hl : list hdrent) i np nl hp hln :
  nth_error hl i = Some (np, nl, hp, hln) ->
  HdBase.hdrs_c bb so hl =
  HdBase.hdrs_c bb so (firstn i hl) ++ istc bb (so + np) nl ++ istc bb (so + hp) hln ++ HdBase.hdrs_c bb so (skipn (S i) hl).
Proof.
  intros E.
  pose proof (nth_error_split _ _ E) as (l1 & l2 & -> & Hl1). subst i.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite skipn_app. replace (S (length l1) - length l1)%nat with 1%nat by lia.
  rewrite skipn_all2 by lia. cbn [skipn app].
  unfold HdBase.hdrs_c. rewrite flat_map_app. cbn [flat_map]. reflexivity.
Qed.

Lemma set_hvl_split (hl : list hdrent) i np nl hp hln vl :
  nth_error hl i = Some (np, nl, hp, hln) ->
  set_hvl hl i vl = firstn i hl ++ [(np, nl, hp, vl)] ++ skipn (S i) hl.
Proof. intros E. unfold set_hvl. rewrite E. reflexivity. Qed.

Lemma set_hvl_nth (hl : list hdrent) i np nl hp hln vl :
  nth_error hl i = Some (np, nl, hp, hln) -> nth_error (set_hvl hl i vl) i = Some (np, nl, hp, vl).
Proof.
  intros E. rewrite (set_hvl_split _ _ _ _ _ _ _ E).
  pose proof (nth_error_split _ _ E) as (l1 & l2 & -> & Hl1). subst i.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma set_hvl_length (hl : list hdrent) i vl : length (set_hvl hl i vl) = length hl.
Proof.
  unfold set_hvl. destruct (nth_error hl i) as [[[[a b] c] d]|] eqn:E; [|reflexivity].
  pose proof (nth_error_split _ _ E) as (l1 & l2 & -> & Hl1). subst i.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite skipn_app. replace (S (length l1) - length l1)%nat with 1%nat by lia.
  rewrite skipn_all2 by lia. cbn [skipn app]. rewrite !length_app. cbn [length]. reflexivity.
Qed.

Lemma set_hvl_other (hl : list hdrent) i j vl :
  j <> i -> nth_error (set_hvl hl i vl) j = nth_error hl j.
Proof.
  intros Hji. unfold set_hvl. destruct (nth_error hl i) as [[[[a b] c] d]|] eqn:E; [|reflexivity].
  pose proof (nth_error_split _ _ E) as (l1 & l2 & -> & Hl1). subst i.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite skipn_app. replace (S (length l1) - length l1)%nat with 1%nat by lia.
  rewrite skipn_all2 by lia. cbn [skipn app].
  destruct (Nat.lt_ge_cases j (length l1)).
  - rewrite !nth_error_app1 by lia. reflexivity.
  - rewrite !nth_error_app2 by lia. destruct (j - length l1)%nat eqn:Ej; [lia|]. reflexivity.
Qed.

(** The table region split around the value of entry [i]. *)
Lemma hdr_split_v m0 fpw F m p hb ho bb so (hl : list hdrent) ht i np nl hp hln :
  nth_error hl i = Some (np, nl, hp, hln) ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so hl) ++ ht) :: F) m ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so (firstn i hl) ++ istc bb (so + np) nl)) ::
               mb p hb (ho + 32 * Z.of_nat i + 16) (cmv (istc bb (so + hp) hln)) ::
               mb p hb (ho + 32 * Z.of_nat i + 32) (cmv (HdBase.hdrs_c bb so (skipn (S i) hl)) ++ ht) :: F) m.
Proof.
  intros E Hm.
  rewrite (hdrs_split _ _ _ _ _ _ _ _ E) in Hm.
  assert (Hi : length (firstn i hl) = i) by (rewrite length_firstn; assert (i < length hl)%nat by (apply nth_error_Some; congruence); lia).
  rewrite !cmv_app, <- !app_assoc in Hm.
  rewrite (app_assoc (cmv (HdBase.hdrs_c bb so (firstn i hl)))) in Hm.
  apply minv_split3 in Hm.
  rewrite !length_app, hdrs_len, Hi in Hm. change (length (cmv (istc _ _ _))) with 16%nat in Hm.
  rewrite <- cmv_app in Hm.
  replace (ho + Z.of_nat (32 * i + 16)) with (ho + 32 * Z.of_nat i + 16) in Hm by lia.
  replace (ho + 32 * Z.of_nat i + 16 + Z.of_nat 16) with (ho + 32 * Z.of_nat i + 32) in Hm by lia.
  exact Hm.
Qed.

Lemma hdr_merge_v m0 fpw F m p hb ho bb so (hl : list hdrent) ht i np nl hp hln vl :
  nth_error hl i = Some (np, nl, hp, hln) -> 0 <= ho ->
  ho + Z.of_nat (length (cmv (HdBase.hdrs_c bb so hl) ++ ht)) < Ptrofs.modulus ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so (firstn i hl) ++ istc bb (so + np) nl)) ::
               mb p hb (ho + 32 * Z.of_nat i + 16) (cmv (istc bb (so + hp) vl)) ::
               mb p hb (ho + 32 * Z.of_nat i + 32) (cmv (HdBase.hdrs_c bb so (skipn (S i) hl)) ++ ht) :: F) m ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so (set_hvl hl i vl)) ++ ht) :: F) m.
Proof.
  intros E H0 Hb Hm.
  pose proof (set_hvl_nth _ _ _ _ _ _ vl E) as E'.
  assert (Hi : length (firstn i hl) = i) by (rewrite length_firstn; assert (i < length hl)%nat by (apply nth_error_Some; congruence); lia).
  assert (Hf : firstn i (set_hvl hl i vl) = firstn i hl /\ skipn (S i) (set_hvl hl i vl) = skipn (S i) hl).
  { rewrite (set_hvl_split _ _ _ _ _ _ _ E). rewrite firstn_app, Hi, firstn_firstn, Nat.min_id, Nat.sub_diag, firstn_O, app_nil_r.
    split; [reflexivity|]. rewrite skipn_app, Hi. replace (S i - i)%nat with 1%nat by lia.
    rewrite skipn_all2 by lia. reflexivity. }
  destruct Hf as [Hf1 Hf2].
  rewrite (hdrs_split _ _ _ _ _ _ _ _ E'), Hf1, Hf2.
  rewrite !cmv_app, <- !app_assoc.
  rewrite (app_assoc (cmv (HdBase.hdrs_c bb so (firstn i hl)))). rewrite <- cmv_app.
  apply minv_merge3; [exact H0| |].
  - rewrite (hdrs_split _ _ _ _ _ _ _ _ E) in Hb. rewrite !cmv_app, !length_app in Hb. rewrite !cmv_app, !length_app.
    change (length (cmv (istc _ _ _))) with 16%nat in *. lia.
  - assert (LA : length (cmv (HdBase.hdrs_c bb so (firstn i hl) ++ istc bb (so + np) nl)) = (32 * i + 16)%nat)
      by (rewrite cmv_app, length_app, hdrs_len, Hi; reflexivity).
    rewrite LA. change (length (cmv (istc _ _ _))) with 16%nat.
    replace (ho + Z.of_nat (32 * i + 16)) with (ho + 32 * Z.of_nat i + 16) by lia.
    replace (ho + 32 * Z.of_nat i + 16 + Z.of_nat 16) with (ho + 32 * Z.of_nat i + 32) by lia.
    exact Hm.
Qed.

(** [host = hdr[host_idx].v]: a struct copy into the local [host]. *)
Lemma hostv_copy (bf : ident -> block) m0 fpw hb ho bb so k le L m R i j (hl : list hdrent) ht idx np nl hp hln Y (Pst : state -> Prop) :
  temps le L -> assoc _hdr L = Some (Vptr hb (Ptrofs.repr ho)) -> assoc _host_idx L = Some (Vint (Int.repr idx)) ->
  0 <= idx <= Int.max_signed -> nth_error hl (Z.to_nat idx) = Some (np, nl, hp, hln) ->
  (8 | ho) -> Mem.valid_block m0 hb -> ~ Mem.valid_block m0 (bf _host__1) ->
  minv m0 fpw R m -> nth_error R i = Some (mb Writable hb ho (cmv (HdBase.hdrs_c bb so hl) ++ ht)) ->
  nth_error R j = Some (mb Freeable (bf _host__1) 0 Y) -> length Y = 16%nat ->
  (forall m', minv m0 fpw (set_nth j (mb Freeable (bf _host__1) 0 (cmv (istc bb (so + hp) hln))) R) m' ->
     reaches (State fmain Sskip k (env_of bf) le m') Pst) ->
  reaches (State fmain (Sassign (Evar _host__1 (Tstruct _ist noattr))
     (Efield (Ederef (Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) (Etempvar _host_idx tint)
        (tptr (Tstruct _http_hdr noattr))) (Tstruct _http_hdr noattr)) _v (Tstruct _ist noattr)))
     k (env_of bf) le m) Pst.
Proof.
  intros HL Eh Ei Hidx En Ah Vh Fh Hm Hi Hj HY Hk.
  pose proof (minv_seps _ _ _ _ Hm) as Hs.
  pose proof (seps_nth _ _ i _ Hs Hi) as Hreg.
  pose proof (seps_bounds _ _ _ _ _ _ _ Hs Hi) as [B1 B2].
  pose proof (hdr_v_fact _ _ _ _ _ _ _ _ _ _ _ _ _ Hreg En) as HV.
  pose proof (mb_bounds _ _ _ _ _ HV) as [V1 V2].
  rewrite Z2Nat.id in HV, V1, V2 by lia.
  change (length (cmv _)) with 16%nat in V2.
  destruct (minv_storebytes_raw _ _ _ _ j Freeable (bf _host__1) 0 Y 0 (cmv (istc bb (so + hp) hln)) Hm Hj ltac:(constructor))
    as [m' [Hst Hm']]; [lia | change (length (cmv _)) with 16%nat; rewrite HY; lia | left; exact Fh |].
  assert (Ea : Ptrofs.add (Ptrofs.add (Ptrofs.repr ho) (Ptrofs.mul (Ptrofs.repr 32) (Ptrofs.of_ints (Int.repr idx)))) (Ptrofs.repr 16)
               = Ptrofs.repr (ho + 32 * idx + 16)).
  { rewrite ptr_idx by lia. rewrite Z2Nat.id by lia. reflexivity. }
  eapply r_assign_copy with (b := bf _host__1) (ofs := Ptrofs.zero) (b' := hb) (ofs' := Ptrofs.repr (ho + 32 * idx + 16))
                            (bytes := cmv (istc bb (so + hp) hln)).
  - eapply eval_Evar_local. reflexivity.
  - eapply eval_Elvalue; [| apply deref_loc_copy; reflexivity].
    rewrite <- Ea. eapply eval_Efield_struct_off; [| reflexivity | vm_compute; reflexivity].
    eapply eval_Elvalue; [| apply deref_loc_copy; reflexivity].
    eapply eval_Ederef. eapply eval_Ebinop; [apply eval_Etempvar; apply HL; exact Eh | apply eval_Etempvar; apply HL; exact Ei |].
    reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia). change (alignof_blockcopy ge _) with 8.
    apply Z.divide_add_r; [apply Z.divide_add_r; [exact Ah | exists (4 * idx); lia] | exists 2; lia].
  - change (alignof_blockcopy ge _) with 8. rewrite Ptrofs.unsigned_zero. exists 0; reflexivity.
  - left. intro E. rewrite E in Vh. contradiction.
  - destruct HV as (_ & _ & [Hl _]). rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia).
    change (sizeof ge _) with 16. exact Hl.
  - rewrite Ptrofs.unsigned_zero. exact Hst.
  - apply Hk. replace (cmv (istc bb (so + hp) hln)) with (splice Y (Z.to_nat (0 - 0)) (cmv (istc bb (so + hp) hln))); [exact Hm'|].
    unfold splice. cbn [Z.to_nat Z.sub firstn app]. change (length (cmv _)) with 16%nat.
    rewrite skipn_all2 by lia. apply app_nil_r.
Qed.

Lemma vconn_snd X aa al ha hl :
  exists hl', snd (vconn_m X None aa al (Some (ha, hl))) = Some (ha, hl') /\ (hl' = hl \/ exists pa pl, port_m X ha hl = Some (pa, pl) /\ hl' = hl - (pl + 1)).
Proof.
  unfold vconn_m.
  destruct (port_m X ha hl) as [[pa pl]|] eqn:Ep;
  repeat (first [ match goal with |- context [match ?c with true => _ | false => _ end] => destruct c end
                | match goal with |- context [match ?p with (_, _) => _ end] => destruct p end
                | match goal with |- context [match ?p with Some _ => _ | None => _ end] => destruct p as [[? ?]|] end ]);
  cbn [snd];
  first [ exists hl; split; [reflexivity | left; reflexivity]
        | eexists; split; [reflexivity | right; eauto] ].
Qed.

Lemma hdr_split_vz m0 fpw F m p hb ho bb so (hl : list hdrent) ht idx np nl hp hln :
  0 <= idx -> nth_error hl (Z.to_nat idx) = Some (np, nl, hp, hln) ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so hl) ++ ht) :: F) m ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so (firstn (Z.to_nat idx) hl) ++ istc bb (so + np) nl)) ::
               mb p hb (ho + 32 * idx + 16) (cmv (istc bb (so + hp) hln)) ::
               mb p hb (ho + 32 * idx + 32) (cmv (HdBase.hdrs_c bb so (skipn (S (Z.to_nat idx)) hl)) ++ ht) :: F) m.
Proof. intros H0 E Hm. pose proof (hdr_split_v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Hm) as H. rewrite Z2Nat.id in H by lia. exact H. Qed.

Lemma hdr_merge_vz m0 fpw F m p hb ho bb so (hl : list hdrent) ht idx np nl hp hln vl :
  0 <= idx -> nth_error hl (Z.to_nat idx) = Some (np, nl, hp, hln) -> 0 <= ho ->
  ho + Z.of_nat (length (cmv (HdBase.hdrs_c bb so hl) ++ ht)) < Ptrofs.modulus ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so (firstn (Z.to_nat idx) hl) ++ istc bb (so + np) nl)) ::
               mb p hb (ho + 32 * idx + 16) (cmv (istc bb (so + hp) vl)) ::
               mb p hb (ho + 32 * idx + 32) (cmv (HdBase.hdrs_c bb so (skipn (S (Z.to_nat idx)) hl)) ++ ht) :: F) m ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so (set_hvl hl (Z.to_nat idx) vl)) ++ ht) :: F) m.
Proof. intros H0 E Ho Hb Hm. eapply hdr_merge_v; [exact E | exact Ho | exact Hb | rewrite Z2Nat.id by lia; exact Hm]. Qed.

Lemma fp_istc p b o x1 y1 z1 x2 y2 z2 :
  forall b' o', m_footprint (mb p b o (cmv (istc x2 y2 z2))) b' o' <-> m_footprint (mb p b o (cmv (istc x1 y1 z1))) b' o'.
Proof. intros b' o'. cbn. tauto. Qed.

Lemma fp_hv_fpw (fpw : block -> Z -> Prop) m0 hb ho n p idx x1 y1 z1 :
  (forall o, ho <= o < ho + 32 * n -> fpw hb o) -> 0 <= idx < n ->
  forall b o, m_footprint (mb p hb (ho + 32 * idx + 16) (cmv (istc x1 y1 z1))) b o -> Mem.valid_block m0 b -> fpw b o.
Proof. intros H Hi b o [-> Ho] _. apply H. change (length (cmv (istc x1 y1 z1))) with 16%nat in Ho. lia. Qed.

(** The same with the terminating entry [T] already written after the
    parsed headers. *)
Lemma hostv_copy_t (bf : ident -> block) m0 fpw hb ho bb so k le L m R i j (hl : list hdrent) T ht idx np nl hp hln Y (Pst : state -> Prop) :
  temps le L -> assoc _hdr L = Some (Vptr hb (Ptrofs.repr ho)) -> assoc _host_idx L = Some (Vint (Int.repr idx)) ->
  0 <= idx <= Int.max_signed -> nth_error hl (Z.to_nat idx) = Some (np, nl, hp, hln) ->
  (8 | ho) -> Mem.valid_block m0 hb -> ~ Mem.valid_block m0 (bf _host__1) ->
  minv m0 fpw R m -> nth_error R i = Some (mb Writable hb ho (cmv (HdBase.hdrs_c bb so hl ++ T) ++ ht)) ->
  nth_error R j = Some (mb Freeable (bf _host__1) 0 Y) -> length Y = 16%nat ->
  (forall m', minv m0 fpw (set_nth j (mb Freeable (bf _host__1) 0 (cmv (istc bb (so + hp) hln))) R) m' ->
     reaches (State fmain Sskip k (env_of bf) le m') Pst) ->
  reaches (State fmain (Sassign (Evar _host__1 (Tstruct _ist noattr))
     (Efield (Ederef (Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) (Etempvar _host_idx tint)
        (tptr (Tstruct _http_hdr noattr))) (Tstruct _http_hdr noattr)) _v (Tstruct _ist noattr)))
     k (env_of bf) le m) Pst.
Proof.
  intros HL Eh Ei Hidx En Ah Vh Fh Hm Hi. rewrite cmv_app, <- app_assoc in Hi.
  eapply hostv_copy; eassumption.
Qed.

Lemma hdr_split_vzt m0 fpw F m p hb ho bb so (hl : list hdrent) T ht idx np nl hp hln :
  0 <= idx -> nth_error hl (Z.to_nat idx) = Some (np, nl, hp, hln) ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so hl ++ T) ++ ht) :: F) m ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so (firstn (Z.to_nat idx) hl) ++ istc bb (so + np) nl)) ::
               mb p hb (ho + 32 * idx + 16) (cmv (istc bb (so + hp) hln)) ::
               mb p hb (ho + 32 * idx + 32) (cmv (HdBase.hdrs_c bb so (skipn (S (Z.to_nat idx)) hl) ++ T) ++ ht) :: F) m.
Proof.
  intros H0 E Hm. rewrite cmv_app, <- app_assoc in Hm.
  pose proof (hdr_split_vz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 E Hm) as H.
  rewrite (cmv_app (HdBase.hdrs_c bb so (skipn _ hl))), <- app_assoc. exact H.
Qed.

Lemma hdr_merge_vzt m0 fpw F m p hb ho bb so (hl : list hdrent) T ht idx np nl hp hln vl :
  0 <= idx -> nth_error hl (Z.to_nat idx) = Some (np, nl, hp, hln) -> 0 <= ho ->
  ho + Z.of_nat (length (cmv (HdBase.hdrs_c bb so hl ++ T) ++ ht)) < Ptrofs.modulus ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so (firstn (Z.to_nat idx) hl) ++ istc bb (so + np) nl)) ::
               mb p hb (ho + 32 * idx + 16) (cmv (istc bb (so + hp) vl)) ::
               mb p hb (ho + 32 * idx + 32) (cmv (HdBase.hdrs_c bb so (skipn (S (Z.to_nat idx)) hl) ++ T) ++ ht) :: F) m ->
  minv m0 fpw (mb p hb ho (cmv (HdBase.hdrs_c bb so (set_hvl hl (Z.to_nat idx) vl) ++ T) ++ ht) :: F) m.
Proof.
  intros H0 E Ho Hb Hm. rewrite (cmv_app (HdBase.hdrs_c bb so (skipn _ hl))), <- app_assoc in Hm.
  rewrite cmv_app, <- app_assoc.
  eapply hdr_merge_vz; [exact H0 | exact E | exact Ho | | exact Hm].
  rewrite cmv_app, <- app_assoc in Hb. exact Hb.
Qed.

Lemma vconn_none X aa al : fst (vconn_m X None aa al None) = 0 \/ fst (vconn_m X None aa al None) = -1.
Proof.
  unfold vconn_m.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst]; auto.
Qed.

Lemma vconn_range X sch aa al h :
  fst (vconn_m X sch aa al h) = 0 \/ fst (vconn_m X sch aa al h) = -1 \/ fst (vconn_m X sch aa al h) = -2.
Proof.
  unfold vconn_m. destruct sch; [cbn; auto|].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         | |- context [match ?p with (_, _) => _ end] => destruct p
         | |- context [match ?p with Some _ => _ | None => _ end] => destruct p as [[? ?]|]
         end; cbn [fst]; auto.
Qed.

Lemma vmis_range X sch aa al ha hl : vmis_m X sch aa al ha hl = 0 \/ vmis_m X sch aa al ha hl = -1.
Proof.
  unfold vmis_m.
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         | |- context [match ?p with (_, _) => _ end] => destruct p
         | |- context [match ?p with Some _ => _ | None => _ end] => destruct p as [[? ?]|]
         end; auto.
Qed.

Lemma sgn_ub c k : 0 <= k < 128 -> (Byte.signed c =? k) = (Byte.unsigned c =? k).
Proof.
  intros Hk. unfold Byte.signed. pose proof (Byte.unsigned_range c).
  change Byte.half_modulus with 128. change Byte.modulus with 256 in *.
  destruct (zlt (Byte.unsigned c) 128); [reflexivity|].
  destruct (Z.eqb_spec (Byte.unsigned c - 256) k); destruct (Z.eqb_spec (Byte.unsigned c) k); lia.
Qed.

Lemma host_of_pi s p : host_of (hset_pi s p) = host_of s.
Proof. reflexivity. Qed.

Lemma vconn_snd_none X aa al : snd (vconn_m X None aa al None) = None.
Proof.
  unfold vconn_m.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.
