(** * [istfind]: the first occurrence of a character in a [struct ist]

    Used by [http_msg_complete_header] as [istlen(istfind(n, '_'))]: the
    result's length is the length of the suffix that starts at the first
    [chr], or 0 when there is none ([ufind]). *)
From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee RqBase MachC HdCBase.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Fixpoint ufind (ch : Z) (s : list byte) : Z :=
  match s with
  | [] => 0
  | c :: s' => if Byte.signed c =? ch then Z.of_nat (length s) else ufind ch s'
  end.

Lemma ufind_skip ch s i :
  (i < length s)%nat -> Byte.signed (nth i s Byte.zero) <> ch ->
  ufind ch (skipn i s) = ufind ch (skipn (S i) s).
Proof.
  revert s. induction i as [|i IH]; intros [|c s] Hi Hc; cbn [ufind skipn nth length] in *; try lia.
  - destruct (Z.eqb_spec (Byte.signed c) ch); [contradiction|reflexivity].
  - apply IH; [lia|exact Hc].
Qed.

Lemma ufind_hit ch s i :
  (i < length s)%nat -> Byte.signed (nth i s Byte.zero) = ch ->
  ufind ch (skipn i s) = Z.of_nat (length s) - Z.of_nat i.
Proof.
  revert s. induction i as [|i IH]; intros [|c s] Hi Hc; cbn [ufind skipn nth length] in *; try lia.
  - rewrite Hc, Z.eqb_refl. lia.
  - rewrite IH by lia. lia.
Qed.

Lemma ufind_end ch s : ufind ch (skipn (length s) s) = 0.
Proof. rewrite skipn_all. reflexivity. Qed.

(** A call to [ist2] writing a local of the callee: the block is read off
    the environment. *)
Ltac call_ist2_local :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _ist2 _) (Eaddrof (Evar ?rid _) _ :: _)) _ ?en ?le ?mm) _ =>
  let b := eval cbv in (match en ! rid with Some (b, _) => b | None => xH end) in
  let i := find_mb R b O in
  lazymatch i with (?n, mb ?pp _ _ (cmv ?c)) =>
  let Hc := fresh "Hc" in assert (Hc : length (cmv c) = 16%nat) by reflexivity;
  eapply r_call_spec with (fd := Internal f_ist2);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form2; eapply ist2_spec with (p := pp);
    [ exact I | solve_perm | exact Hc | exists 0; reflexivity | exact I | exact I
    | apply seps1; exact (seps_nth _ _ n _ (minv_seps _ _ _ _ Hm) eq_refl) ]
  | let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
    let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [Hs Hu] le' HL'; cbn [opt_upd] in HL';
    let Hm' := fresh "Hm" in
    pose proof (minv_call_nth _ _ _ _ _ n _ _ Hm eq_refl Hs) as Hm';
    clear Hm Hs HL;
    specialize (Hm' ltac:(apply fp_mb; rewrite Hc; reflexivity) Hu);
    specialize (Hm' ltac:(intros ?b ?o [? _] Hv; subst;
      lazymatch goal with Hf : ~ Mem.valid_block _ b |- _ => contradiction end)); clear Hu Hc;
    cbn [set_nth] in Hm' ]
  end end.

Ltac fin_find Hk :=
  finish_ret Hk;
  match goal with Hs : _ |= seps _ |- _ =>
    split; [eexists; apply seps1; exact (seps_nth _ _ 0 _ Hs eq_refl)
           | eapply Mem.unchanged_on_implies; [eassumption|]; simpl; tauto] end.

Lemma istfind_spec k m p bres ores cs pi bi oi sb so (s : list byte) q ch :
  is_call_cont k -> perm_order p Writable -> length (cmv cs) = 16%nat -> (8 | ores) -> (8 | oi) ->
  -128 <= ch <= 127 ->
  m |= seps [mb p bres ores (cmv cs);
             mb pi bi oi (cmv [(Mptr, Vptr sb (Ptrofs.repr so)); (Mint64, Vlong (Int64.repr (Z.of_nat (length s))))]);
             mb q sb so (map Byte s)] ->
  reaches (Callstate (Internal f_istfind) [Vptr bres (Ptrofs.repr ores); Vptr bi (Ptrofs.repr oi); Vint (Int.repr ch)] k m)
    (fun S => exists v m', S = Returnstate v k m' /\
       (exists po, m' |= seps [mb p bres ores (cmv [(Mptr, Vptr sb (Ptrofs.repr po)); (Mint64, Vlong (Int64.repr (ufind ch s)))])]) /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p bres ores (cmv cs)]) b o) m m').
Proof.
  intros Hk Hp Hl Ha Hai Hch H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb p bres ores (cmv cs)]) b o)
                 [mb p bres ores (cmv cs);
                  mb pi bi oi (cmv [(Mptr, Vptr sb (Ptrofs.repr so)); (Mint64, Vlong (Int64.repr (Z.of_nat (length s))))]);
                  mb q sb so (map Byte s)] m) by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & (HX2 & _) & _) & _).
  pose proof (mb_bounds _ _ _ _ _ HX2) as [Bs1 Bs2]. rewrite length_map in Bs2.
  setup_callee.
  run_to_loop.
  set (n := Z.of_nat (length s)) in *.
  lazymatch goal with
  | |- reaches (State ?f ?st ?kk ?ee _ _) ?Q =>
      assert (LOOP : forall d i le' m', d = Z.to_nat (n - i) -> 0 <= i <= n ->
        temps le' [(_chr, Vint (Int.repr ch)); (__res, Vptr bres (Ptrofs.repr ores))] ->
        minv m (fun (b : block) (o : Z) => m_footprint (seps [mb p bres ores (cmv cs)]) b o)
          [mb Freeable b2 0 (cmv (repeat (Mint8unsigned, Vundef) 16));
           mb Freeable b1 0 (cmv (repeat (Mint8unsigned, Vundef) 16));
           mb Freeable b0 0 (cmv [(Mptr, Vptr sb (Ptrofs.repr (so + i))); (Mint64, Vlong (Int64.repr (n - i)))]);
           mb Freeable b 0 (cmv [(Mptr, Vptr sb (Ptrofs.repr so)); (Mint64, Vlong (Int64.repr n))]);
           mb p bres ores (cmv cs);
           mb pi bi oi (cmv [(Mptr, Vptr sb (Ptrofs.repr so)); (Mint64, Vlong (Int64.repr n))]);
           mb q sb so (map Byte s)] m' ->
        ufind ch s = ufind ch (skipn (Z.to_nat i) s) ->
        reaches (State f st kk ee le' m') Q)
  end.
  2: { eapply (LOOP _ 0); [reflexivity|lia| | |reflexivity].
       - eapply temps_weaken; [exact HL|]; repeat constructor; solve_assoc.
       - rewrite Z.add_0_r, Z.sub_0_r. exact Hm. }
  clear dependent le. clear Hm.
  intros d. induction d as [|d IH]; intros i le m' Ed Hi HL Hm Hpre.
  - step. repeat step. split_if; [|lia].
    repeat step. call_ist2_local. repeat step.
    replace (ufind ch s) with (Int.signed (Int.repr 0)).
    2: { rewrite Hpre. replace (Z.to_nat i) with (length s) by lia. rewrite ufind_end. reflexivity. }
    fin_find Hk.
  - step. repeat step. split_if; [lia|]. repeat step.
    assert (Hlt : (Z.to_nat i < length s)%nat) by lia.
    destruct (Z.eqb_spec (Byte.signed (nth (Z.to_nat i) s Byte.zero)) ch) as [Ec|Ec].
    + repeat step. call_ist2_local. repeat step.
      replace (ufind ch s) with (n - i - 1 + 1).
      2: { rewrite Hpre, ufind_hit by assumption. subst n. lia. }
      fin_find Hk.
    + run_to_loop.
      lazymatch goal with H : minv _ _ _ ?mm |- reaches (State _ _ _ _ _ ?mm) _ =>
        replace (n - i - 1) with (n - (i + 1)) in H by lia;
        eapply (IH (i + 1)); [lia|lia| |exact H|] end.
      * eapply temps_weaken; [eassumption|]; repeat constructor; solve_assoc.
      * rewrite Hpre. replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. apply ufind_skip; assumption.
Qed.

(** The slice [X[a .. a+l)] of a buffer region. *)
Lemma mb_slice_imp q bs bo (X : list byte) a l :
  vok X a l -> massert_imp (mb q bs bo (map Byte X)) (mb q bs (bo + a) (map Byte (sub X a l))).
Proof.
  intros (H1 & H2 & H3). split.
  - intros m H. exact (mb_slice m q bs bo X a l H H1 H2 H3).
  - intros b o [-> Ho]. split; [reflexivity|]. unfold sub in Ho.
    rewrite length_map, length_firstn, length_skipn in Ho. rewrite length_map. lia.
Qed.

(** The call as [http_msg_complete_header] makes it: [istfind(n, '_')]
    on a name inside the buffer. *)
Lemma istfind_call k m p bres ores cs pi bi oi bs bo q (X : list byte) a l :
  is_call_cont k -> perm_order p Writable -> length (cmv cs) = 16%nat -> (8 | ores) -> (8 | oi) -> vok X a l ->
  m |= seps [mb p bres ores (cmv cs); mb pi bi oi (cmv (istc bs (bo + a) l)); mb q bs bo (map Byte X)] ->
  reaches (Callstate (Internal f_istfind) [Vptr bres (Ptrofs.repr ores); Vptr bi (Ptrofs.repr oi); Vint (Int.repr 95)] k m)
    (fun S => exists v m', S = Returnstate v k m' /\
       (exists po, m' |= seps [mb p bres ores (cmv (istc bs po (ufind 95 (sub X a l))))]) /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p bres ores (cmv cs)]) b o) m m').
Proof.
  intros Hk Hp Hl Ha Hai Hv H.
  assert (Hn : Z.of_nat (length (sub X a l)) = l).
  { destruct Hv as (H1 & H2 & H3). unfold sub. rewrite length_firstn, length_skipn. lia. }
  unfold istc in *.
  eapply istfind_spec; [exact Hk|exact Hp|exact Hl|exact Ha|exact Hai|lia|].
  rewrite <- Hn in H.
  eapply sep_imp; [exact H|apply massert_imp_refl|].
  apply sepconj_morph_1; [apply massert_imp_refl|].
  apply sepconj_morph_1; [apply mb_slice_imp; exact Hv|apply massert_imp_refl].
Qed.

Lemma ufind_range ch s : 0 <= ufind ch s <= Z.of_nat (length s).
Proof.
  induction s as [|c s IH]; cbn [ufind length]; [lia|].
  destruct (Byte.signed c =? ch); lia.
Qed.

(** [istlen(istfind(n, '_'))] is non-zero iff the name has an underscore. *)
Lemma ufind_us s : (ufind 95 s =? 0) = negb (has_us_b s).
Proof.
  unfold has_us_b. induction s as [|c s IH]; [reflexivity|]. cbn [ufind existsb length].
  destruct (Byte.signed c =? 95); [cbn; lia|exact IH].
Qed.
