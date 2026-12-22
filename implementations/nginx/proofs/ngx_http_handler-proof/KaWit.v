(** * IV20: the hypotheses of [KaRun] have a model

    A concrete global environment ([wge], that of the extracted unit) and,
    for every tuple of fields in the ranges of [ReqRep], a concrete memory
    holding a request, its connection and its log.  So [ka_run_model] is not
    vacuous, and [KaRun wge] is exactly the graph of [handler_keepalive]
    ([ka_run_exact]). *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_handler_extract ClightDet KaDefs KaRun.
Import ListNotations.
Local Open Scope Z_scope.

Definition wge : genv := globalenv prog.

Definition run_phases_fd : fundef :=
  External (EF_external "ngx_http_core_run_phases" (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default)) [tptr treq] tvoid cc_default.

Transparent cenv.
Lemma wge_cenv : genv_cenv wge = cenv.
Proof. unfold wge, globalenv, cenv. cbn [genv_cenv]. reflexivity. Qed.
Global Opaque cenv.

Lemma wit_unit : Unit wge run_phases_fd.
Proof.
  split.
  - exact wge_cenv.
  - destruct (Genv.find_symbol wge _ngx_http_core_run_phases) as [b|] eqn:E; [|vm_compute in E; discriminate].
    exists b. split; [reflexivity|]. vm_compute in E. injection E as <-. vm_compute. reflexivity.
  - reflexivity.
  - discriminate.
Qed.

(** ** Filling a block *)
Definition Wb (n : Z) (m : mem) (b : block) : Prop := Mem.range_perm m b 0 n Cur Writable.

Fixpoint apart (d s : Z) (l : list (Z * memory_chunk * val)) : Prop :=
  match l with
  | [] => True
  | (d', ch', _) :: l => (d' + size_chunk ch' <= d \/ d + s <= d') /\ apart d s l
  end.
Fixpoint fits (n : Z) (l : list (Z * memory_chunk * val)) : Prop :=
  match l with
  | [] => True
  | (d, ch, v) :: l => 0 <= d /\ d + size_chunk ch <= n /\ (align_chunk ch | d) /\ apart d (size_chunk ch) l /\ fits n l
  end.

Lemma fill b n l : forall m, Wb n m b -> fits n l ->
  exists m', (forall b' ofs k p, Mem.perm m b' ofs k p <-> Mem.perm m' b' ofs k p) /\
    (forall d ch v, In (d, ch, v) l -> Mem.load ch m' b d = Some (Val.load_result ch v)) /\
    (forall d s, apart d s l -> forall ch, size_chunk ch = s -> Mem.load ch m' b d = Mem.load ch m b d) /\
    (forall b' ch d, b' <> b -> Mem.load ch m' b' d = Mem.load ch m b' d).
Proof.
  induction l as [|[[d ch] v] l IH]; intros m W F.
  - exists m. repeat split; auto. intros d ch v [].
  - destruct F as (D0 & Dn & Da & Ap & F).
    destruct (Mem.valid_access_store m ch b d v) as [m1 St].
    { split; [|exact Da]. intros x Hx. apply W. lia. }
    assert (Pm : forall b' ofs k p, Mem.perm m b' ofs k p <-> Mem.perm m1 b' ofs k p).
    { split; [eapply Mem.perm_store_1|eapply Mem.perm_store_2]; exact St. }
    destruct (IH m1) as (m' & P & L & O & B); [intros x Hx; apply Pm, W, Hx|exact F|].
    exists m'. split; [intros; rewrite Pm; apply P|]. split; [|split].
    + intros d' ch' v' [E|I]; [|exact (L _ _ _ I)]. injection E as <- <- <-.
      rewrite (O _ _ Ap _ eq_refl). exact (Mem.load_store_same _ _ _ _ _ _ St).
    + intros d' s' (A1 & A2) ch' Sz. rewrite (O _ _ A2 _ Sz).
      apply (Mem.load_store_other _ _ _ _ _ _ St). right. lia.
    + intros b' ch' d' N. rewrite (B _ _ _ N). apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.
Qed.

Ltac divides := match goal with |- (?a | ?b) => exists (b / a); vm_compute; reflexivity end.

(** ** The memory *)
Section Wit.
  Variable i : K.ka_in.
  Hypothesis Mr : 0 <= K.ka_method i <= Int64.max_unsigned.
  Hypothesis Vr : 0 <= K.ka_version i <= Int64.max_unsigned.
  Hypothesis Cr : 0 <= K.ka_ctype i <= 3.
  Hypothesis Or : 0 <= K.ka_old i <= 1.

  Definition req_fields (bc : block) : list (Z * memory_chunk * val) :=
    [ (8, Mint64, Vptr bc Ptrofs.zero);
      (832, Mint64, Vlong (Int64.repr (K.ka_method i)));
      (840, Mint64, Vlong (Int64.repr (K.ka_version i)));
      (440, Mint32, Vint (Int.repr (K.ka_ctype i)));
      (424, Mint64, Vlong Int64.zero);
      (1140, Mint32, Vint Int.zero);
      (1144, Mint32, Vint Int.zero);
      (1148, Mint32, Vint (Int.repr (2 * K.ka_old i))) ].

  Theorem wit_rep : exists m b, ReqRep wge m b Ptrofs.zero i.
  Proof.
    destruct (Mem.alloc Mem.empty 0 1344) as [m1 b] eqn:A1.
    destruct (Mem.alloc m1 0 88) as [m2 bc] eqn:A2.
    destruct (Mem.alloc m2 0 72) as [m3 bl] eqn:A3.
    assert (Vb : Mem.valid_block m1 b) by exact (Mem.valid_new_block _ _ _ _ _ A1).
    assert (Vc : Mem.valid_block m2 bc) by exact (Mem.valid_new_block _ _ _ _ _ A2).
    assert (Nc : bc <> b) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ A2 Vb)).
    assert (Nl : bl <> b).
    { intros ->. exact (Mem.fresh_block_alloc _ _ _ _ _ A3 (Mem.valid_block_alloc _ _ _ _ _ A2 _ Vb)). }
    assert (Wr : Wb 1344 m3 b).
    { intros x Hx. eapply Mem.perm_alloc_1; [exact A3|]. eapply Mem.perm_alloc_1; [exact A2|].
      eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact A1|exact Hx]|constructor]. }
    assert (Wc : Wb 88 m3 bc).
    { intros x Hx. eapply Mem.perm_alloc_1; [exact A3|].
      eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact A2|exact Hx]|constructor]. }
    assert (Wl : Wb 72 m3 bl).
    { intros x Hx. eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact A3|exact Hx]|constructor]. }
    destruct (fill b 1344 (req_fields bc) m3 Wr) as (m4 & P4 & L4 & _ & _).
    { cbn. repeat split; try lia; divides. }
    destruct (fill bc 88 [(80, Mint64, Vptr bl Ptrofs.zero)] m4) as (m & P & L & _ & B).
    { intros x Hx. apply P4, Wc, Hx. }
    { cbn. repeat split; try lia; divides. }
    assert (F : forall d ch v, In (d, ch, v) (req_fields bc) -> Mem.loadv ch m (at_ b Ptrofs.zero d) = Some (Val.load_result ch v)).
    { intros d ch v I. assert (D : 0 <= d /\ d + size_chunk ch <= 1344).
      { cbn in I. repeat (destruct I as [E|I]; [injection E as <- <- <-; cbn; lia|]). destruct I. }
      pose proof (size_chunk_pos ch). unfold at_, Mem.loadv. rewrite at_ofs by (try lia; vm_compute; discriminate). change (Ptrofs.unsigned Ptrofs.zero) with 0.
      rewrite zle_true by (change Ptrofs.modulus with 18446744073709551616; lia).
      rewrite (B b ch (0 + d)) by congruence. exact (L4 d ch v I). }
    assert (Lc : Mem.loadv Mint64 m (Vptr bc (Ptrofs.add Ptrofs.zero (Ptrofs.repr 80))) = Some (Vptr bl Ptrofs.zero)).
    { unfold Mem.loadv. replace (Ptrofs.unsigned _) with 80 by reflexivity. rewrite zle_true by (cbn; reflexivity || (change Ptrofs.modulus with 18446744073709551616; cbn; lia)).
      exact (L 80 Mint64 (Vptr bl Ptrofs.zero) (or_introl eq_refl)). }
    pose proof (F 8 Mint64 _ ltac:(cbn; tauto)) as F8.
    pose proof (F 832 Mint64 _ ltac:(cbn; tauto)) as F832.
    pose proof (F 840 Mint64 _ ltac:(cbn; tauto)) as F840.
    pose proof (F 440 Mint32 _ ltac:(cbn; tauto)) as F440.
    pose proof (F 424 Mint64 _ ltac:(cbn; tauto)) as F424.
    pose proof (F 1140 Mint32 _ ltac:(cbn; tauto)) as F1140.
    pose proof (F 1144 Mint32 _ ltac:(cbn; tauto)) as F1144.
    pose proof (F 1148 Mint32 _ ltac:(cbn; tauto)) as F1148.
    exists m, b.
    set (le0 := PTree.set _r (Vptr b Ptrofs.zero) (PTree.empty val)).
    assert (R0 : rin b Ptrofs.zero le0) by apply PTree.gss.
    pose proof (fun f ty d bf H => lv_r wge _ wit_unit b Ptrofs.zero empty_env le0 m f ty d bf R0 H) as Lr.
    pose proof (fun f ty d bf H D => lv_hin wge _ wit_unit b Ptrofs.zero empty_env le0 m f ty d bf R0 H D) as Lh.
    split; try assumption; unfold reads; fold le0.
    - eapply (ev_val wge b Ptrofs.zero _ _ _ _ 832 Mint64); [reflexivity|apply Lr; vm_compute; reflexivity|exact F832].
    - eapply (ev_val wge b Ptrofs.zero _ _ _ _ 840 Mint64); [reflexivity|apply Lr; vm_compute; reflexivity|exact F840].
    - replace (Int.repr (K.ka_ctype i)) with (Int.unsigned_bitfield_extract 0 2 (Int.repr (K.ka_ctype i))).
      + eapply (ev_bits wge b Ptrofs.zero _ _ _ _ 440 0 2); [reflexivity|lia|lia|lia|apply (Lh _ _ 336); [vm_compute; reflexivity|lia]|exact F440].
      + assert (C : K.ka_ctype i = 0 \/ K.ka_ctype i = 1 \/ K.ka_ctype i = 2 \/ K.ka_ctype i = 3) by lia.
        destruct C as [->|[->|[->| ->]]]; vm_compute; reflexivity || (apply f_equal; reflexivity).
    - replace (Int.repr (K.ka_old i)) with (Int.unsigned_bitfield_extract 1 1 (Int.repr (2 * K.ka_old i))).
      + eapply (ev_bits wge b Ptrofs.zero _ _ _ _ 1148 1 1); [reflexivity|lia|lia|lia|apply Lr; vm_compute; reflexivity|exact F1148].
      + assert (C : K.ka_old i = 0 \/ K.ka_old i = 1) by lia. apply Int.same_if_eq.
        destruct C as [->| ->]; vm_compute; reflexivity.
    - replace Int.zero with (Int.unsigned_bitfield_extract 5 1 (Int.repr (2 * K.ka_old i))).
      + eapply (ev_bits wge b Ptrofs.zero _ _ _ _ 1148 5 1); [reflexivity|lia|lia|lia|apply Lr; vm_compute; reflexivity|exact F1148].
      + assert (C : K.ka_old i = 0 \/ K.ka_old i = 1) by lia. apply Int.same_if_eq.
        destruct C as [->| ->]; vm_compute; reflexivity.
    - eexists. eapply (ev_val wge b Ptrofs.zero _ _ _ _ 424 Mint64); [reflexivity|apply (Lh _ _ 320); [vm_compute; reflexivity|lia]|exact F424].
    - eexists. eapply (ev_bits wge b Ptrofs.zero _ _ _ _ 1140 27 1); [reflexivity|lia|lia|lia|apply Lr; vm_compute; reflexivity|exact F1140].
    - eexists. eapply (ev_bits wge b Ptrofs.zero _ _ _ _ 1144 16 1); [reflexivity|lia|lia|lia|apply Lr; vm_compute; reflexivity|exact F1144].
    - replace (sizeof cenv treq) with 1344 by (vm_compute; reflexivity). change (Ptrofs.unsigned Ptrofs.zero) with 0.
      intros x Hx. apply P, P4, Wr. lia.
    - exists 0. reflexivity.
    - replace (sizeof cenv treq) with 1344 by (vm_compute; reflexivity). change (Ptrofs.unsigned Ptrofs.zero) with 0.
      change Ptrofs.max_unsigned with 18446744073709551615. lia.
    - exists bl, Ptrofs.zero. split; [|split; [exact Nl|]].
      + unfold r_log.
        destruct look_conn as (co & Lk & Mb). eapply eval_Elvalue with (bf := Full).
        * eapply eval_Efield_struct with (co := co); [|reflexivity| |].
          { eapply eval_Elvalue; [apply eval_Ederef; eapply (ev_val wge b Ptrofs.zero _ _ _ _ 8 Mint64); [reflexivity|apply Lr; vm_compute; reflexivity|exact F8]|].
            apply deref_loc_copy. reflexivity. }
          { rewrite (un_cenv _ _ wit_unit). exact Lk. }
          { rewrite (fo _ _ wit_unit), Mb. vm_compute. reflexivity. }
        * eapply deref_loc_value; [reflexivity|exact Lc].
      + replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr action_off))) with 64 by (vm_compute; reflexivity).
        split; [change Ptrofs.modulus with 18446744073709551616; lia|]. split.
        * intros x Hx. change (size_chunk Mptr) with 8 in Hx. apply P, P4, Wl. lia.
        * exists 8. reflexivity.
  Qed.

  Theorem ka_run_exact k : KaRun wge i k <-> k = K.handler_keepalive i.
  Proof.
    split; [apply ka_run_model|]. intros ->. destruct wit_rep as (m & b & Rp). exact (ka_run_total _ _ _ _ _ _ wit_unit Rp).
  Qed.
End Wit.

(** Both answers occur: HTTP/1.1 without [Connection] keeps the connection,
    HTTP/1.0 without it and HTTP/1.1 with [Connection: close] do not. *)
Lemma both_answers :
  KaRun wge (K.mkKaIn 2 0 1001 0) 1 /\ KaRun wge (K.mkKaIn 2 0 1000 0) 0 /\ KaRun wge (K.mkKaIn 2 1 1001 0) 0.
Proof.
  assert (Mx : Int64.max_unsigned = 18446744073709551615) by reflexivity.
  repeat split; apply ka_run_exact; cbn; try lia; reflexivity.
Qed.
