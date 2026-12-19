(** * Clight proofs of [h1_validate_connect_authority] and [h1_validate_mismatch_authority] *)
From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach MachH Lbl RqBase HdBase HdCBase HdC HdC2 Find UriM UriFn.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

(** ** [h1_validate_connect_authority], [h1_validate_mismatch_authority] *)

Lemma nd_back_range X f st p : st <= p -> st <= nd_back X f st p <= p.
Proof.
  revert p. induction f as [|f IH]; intros p Hp; cbn [nd_back]; [lia|].
  destruct (Z.ltb_spec st p); [|lia].
  destruct (isdigit_z (ub X (p - 1))); [specialize (IH (p - 1)); lia | lia].
Qed.

Lemma nd_back_lt X f st p : st < p -> nd_back X (S f) st p <= p - 1.
Proof.
  intros H. cbn [nd_back]. rewrite (proj2 (Z.ltb_lt st p)) by lia.
  destruct (isdigit_z (ub X (p - 1))); [|lia].
  pose proof (nd_back_range X f st (p - 1)). lia.
Qed.

Lemma port_m_range X a l pp pl : 0 <= l ->
  port_m X a l = Some (pp, pl) -> a <= pp /\ 0 <= pl /\ pp + pl <= a + l /\ pl + 1 <= l.
Proof.
  intros Hl. unfold port_m. destruct (Z.eqb_spec l 0); [discriminate|].
  intros E.
  destruct (negb (ub X (nd_back X (Z.to_nat l) a (a + l)) =? 58)); [discriminate|].
  assert (R : a <= nd_back X (Z.to_nat l) a (a + l) <= a + l) by (apply nd_back_range; lia).
  assert (R2 : nd_back X (Z.to_nat l) a (a + l) <= a + l - 1).
  { replace (Z.to_nat l) with (S (Z.to_nat (l - 1))) by lia. apply nd_back_lt. lia. }
  destruct (Z.eqb_spec (nd_back X (Z.to_nat l) a (a + l) + 1) (a + l)); inversion E; subst; lia.
Qed.

(** The regions a callee is given, picked out of the caller's list by block
    (the cells may differ by conversion). *)
Ltac pre_pick Hm :=
  lazymatch goal with |- ?mm |= seps ?W =>
  lazymatch type of Hm with minv _ _ ?R _ =>
    let W0 := eval cbn [app] in W in
    let W' := pick_regions W0 R in let F := rm_all W' R in
    let Hw := fresh "Hw" in
    assert (Hw : mm |= seps W') by (apply (minv_seps_pre _ _ R _ W' F Hm); cbn [app]; perm_solve);
    exact Hw
  end end.

Ltac call_ghp :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ (Evar _http_get_host_port _) [Eaddrof (Evar ?rid _) _; ?arg]) _ ?en ?le ?mm) _ =>
  let br := env_blk en rid in
  let ba := arg_blk en L arg in
  lazymatch R with context [mb ?pr br 0 (cmv ?cr)] =>
  lazymatch R with context [mb ?pa ba ?oa (cmv ?ca)] =>
  lazymatch ca with [(Mptr, Vptr ?sb (Ptrofs.repr ?so)); (Mint64, Vlong (Int64.repr ?n))] =>
  lazymatch R with context [mb ?q sb ?bo (map Byte ?X)] =>
  let a := off_of so bo in
  let kk := cgoal tt in
  eapply r_call_spec with (fd := Internal f_http_get_host_port);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form2; eapply (get_host_port_spec kk mm pr br 0 cr pa ba oa q sb bo X a n);
    [ exact I | solve_perm | reflexivity | exists 0; reflexivity | first [exists 0; reflexivity | assumption]
    | lia | lia | lia | (split; [lia | split; lia])
    | change (istc sb (bo + a) n) with ca; pre_seps Hm ]
  | let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
    let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [Hs Hu] le' HL'; cbn [opt_upd] in HL'; clear HL;
    let pp := fresh "pp" in let pl := fresh "pl" in let Ep := fresh "Ep" in
    destruct (port_m X a n) as [[pp pl]|] eqn:Ep;
    [ pose proof (port_m_range X a n pp pl ltac:(lia) Ep); cbn [isto] in Hs; unfold istc in Hs
    | cbn [isto] in Hs; unfold null_ist in Hs ];
    post_w Hm Hs Hu ]
  end end end end end.

Ltac call_dp :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ (Evar _http_is_default_port _) [?a1; ?a2]) _ ?en ?le ?mm) _ =>
  let b1 := arg_blk en L a1 in let b2 := arg_blk en L a2 in
  lazymatch R with context [mb ?p1 b1 ?o1 (cmv ?c1)] =>
  lazymatch R with context [mb ?p2 b2 ?o2 (cmv [(Mptr, Vptr ?sb (Ptrofs.repr ?so)); (Mint64, Vlong (Int64.repr ?n))])] =>
  lazymatch R with context [mb ?q sb ?bo (map Byte ?X)] =>
  let a := off_of so bo in
  let sch := lazymatch c1 with
             | [(Mptr, Vptr sb (Ptrofs.repr ?s1)); (Mint64, Vlong (Int64.repr ?n1))] => let a1 := off_of s1 bo in constr:(Some (a1, n1))
             | _ => constr:(@None (Z * Z)) end in
  call_ro f_http_is_default_port ltac:(idtac; eapply (is_default_port_spec _ mm p1 b1 o1 p2 b2 o2 q sb bo X a n sch);
     [ exact I | first [exists 0; reflexivity | assumption] | first [exists 0; reflexivity | assumption]
     | lia | lia | lia | (split; [lia | split; lia]) | cbn; first [exact I | split; [lia | split; lia]]
     | cbn [isto]; unfold istc, null_ist, g2_regions; cbn [app map lits2]; pre_pick Hm ])
  end end end end.

Ltac call_isttest :=
  first [ call_acc f_isttest isttest_null_spec
        | call_acc f_isttest isttest_ptr_spec;
          [ lazymatch goal with |- ?mm |= mb _ ?sb _ _ => let F := fresh in mb_fact mm sb F; exact F end
          | rewrite length_map; lia | rewrite length_map; lia | ] ].

Ltac vc_run Hk :=
  repeat (first [ lazymatch goal with |- reaches (State _ (Sgoto _) _ _ _ _) _ => goto_local Hk end
                | lazymatch goal with |- reaches (State _ (Scall _ (Evar ?fid _) _) _ _ _ _) _ =>
                    lazymatch fid with
                    | _http_get_host_port => call_ghp
                    | _http_is_default_port => call_dp
                    | _isteq => call_isteq_env
                    | _isteqi => call_isteq_env
                    | _ist2 => call_ist2_local
                    | _istlen => call_acc f_istlen istlen_spec
                    | _isttest => call_isttest
                    end end
                | step | progress canon | split_ifd ]).

Ltac model_dec :=
  repeat (match goal with E : port_m ?X ?a ?l = _ |- context [port_m ?X ?a ?l] => rewrite E end);
  cbn [plen fst snd sch_bytes] in *;
  repeat match goal with H : negb _ = true |- _ => apply negb_eq_true in H | H : negb _ = false |- _ => apply negb_eq_false in H end;
  repeat rewrite beqb_eq; unfold usub, MachC.sub in *;
  repeat (first
    [ match goal with E : ?c = true |- context [?c] => rewrite E end
    | match goal with E : ?c = false |- context [?c] => rewrite E end
    | match goal with |- context [?a =? ?b] =>
        first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia] end ];
    cbn [negb andb orb fst snd]).

Ltac vc_close Hk :=
  let Hm' := fresh "Hm'" in
  intros Hm'; cbn [call_cont]; rewrite ?(call_cont_is _ Hk);
  eexists; split; [reflexivity|];
  split;
  [ cbn [isto]; unfold istc;
    lazymatch goal with |- _ |= seps ?W => lazymatch type of Hm' with minv _ _ ?R _ =>
      let W' := pick_regions W R in let F := rm_all W' R in
      let Hw := fresh "Hw" in
      assert (Hw : _ |= seps W') by (apply (minv_seps_pre _ _ R _ W' F Hm'); cbn [app]; perm_solve);
      exact Hw end end
  | destruct (minv_exit _ _ _ _ Hm') as [_ Hu]; eapply Mem.unchanged_on_implies; [exact Hu|]; simpl; tauto ].

Lemma vconn_host_spec k m ps bsc osc pa ba oa ph bh oh q bs bo X aa al ha hl :
  is_call_cont k -> (8 | osc) -> (8 | oa) -> (8 | oh) -> perm_order ph Writable ->
  0 <= bo -> bo + Z.of_nat (length X) < Ptrofs.modulus -> (0 < length X)%nat -> vok X aa al -> vok X ha hl ->
  m |= seps ([mb ps bsc osc (cmv null_ist); mb pa ba oa (cmv (istc bs (bo + aa) al));
              mb ph bh oh (cmv (istc bs (bo + ha) hl)); mb q bs bo (map Byte X)] ++ g2_regions) ->
  reaches (Callstate (Internal f_h1_validate_connect_authority)
             [Vptr bsc (Ptrofs.repr osc); Vptr ba (Ptrofs.repr oa); Vptr bh (Ptrofs.repr oh)] k m)
    (fun S => exists m', S = Returnstate (Vint (Int.repr (fst (vconn_m X None aa al (Some (ha, hl)))))) k m' /\
       m' |= seps [mb ph bh oh (cmv (isto bs bo (snd (vconn_m X None aa al (Some (ha, hl))))))] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb ph bh oh (cmv (istc bs (bo + ha) hl))]) b o) m m').
Proof.
  intros Hk A1 A2 A3 Hph R1 R2 R0 (V1 & V2 & V3) (W1 & W2 & W3) H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb ph bh oh (cmv (istc bs (bo + ha) hl))]) b o)
                 ([mb ps bsc osc (cmv null_ist); mb pa ba oa (cmv (istc bs (bo + aa) al));
                   mb ph bh oh (cmv (istc bs (bo + ha) hl)); mb q bs bo (map Byte X)] ++ g2_regions) m)
    by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & (HX2 & (HX3 & _) & _) & _) & _).
  pose proof (mb_bounds _ _ _ _ _ HX2) as [B1 B2].
  unfold g2_regions in Hm; cbn [app map lits2] in Hm. unfold istc, null_ist in *.
  setup_callee.
  vc_run Hk.
  all: unfold vconn_m; model_dec.
  all: vc_close Hk.
Qed.

Lemma vconn_nohost_spec k m ps bsc osc pa ba oa q bs bo X aa al :
  is_call_cont k -> (8 | osc) -> (8 | oa) ->
  0 <= bo -> bo + Z.of_nat (length X) < Ptrofs.modulus -> (0 < length X)%nat -> vok X aa al ->
  m |= seps ([mb ps bsc osc (cmv null_ist); mb pa ba oa (cmv (istc bs (bo + aa) al)); mb q bs bo (map Byte X)] ++ g2_regions) ->
  reaches (Callstate (Internal f_h1_validate_connect_authority)
             [Vptr bsc (Ptrofs.repr osc); Vptr ba (Ptrofs.repr oa); Vlong (Int64.repr 0)] k m)
    (fun S => exists m', S = Returnstate (Vint (Int.repr (fst (vconn_m X None aa al None)))) k m' /\
       Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk A1 A2 R1 R2 R0 (V1 & V2 & V3) H.
  assert (Hm : minv m (fun _ _ => False)
                 ([mb ps bsc osc (cmv null_ist); mb pa ba oa (cmv (istc bs (bo + aa) al)); mb q bs bo (map Byte X)] ++ g2_regions) m)
    by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & (HX2 & _) & _) & _).
  unfold g2_regions in Hm; cbn [app map lits2] in Hm. unfold istc, null_ist in *.
  setup_callee.
  vc_run Hk.
  all: unfold vconn_m; model_dec.
  all: fin_ro Hk.
Qed.

Lemma vmis_spec k m ps bsc osc pa ba oa ph bh oh q bs bo X sch aa al ha hl :
  is_call_cont k -> (8 | osc) -> (8 | oa) -> (8 | oh) ->
  0 <= bo -> bo + Z.of_nat (length X) < Ptrofs.modulus -> (0 < length X)%nat -> vok X aa al -> vok X ha hl ->
  match sch with Some (sa, sl) => vok X sa sl | None => True end ->
  m |= seps ([mb ps bsc osc (cmv (isto bs bo sch)); mb pa ba oa (cmv (istc bs (bo + aa) al));
              mb ph bh oh (cmv (istc bs (bo + ha) hl)); mb q bs bo (map Byte X)] ++ g2_regions) ->
  reaches (Callstate (Internal f_h1_validate_mismatch_authority)
             [Vptr bsc (Ptrofs.repr osc); Vptr ba (Ptrofs.repr oa); Vptr bh (Ptrofs.repr oh)] k m)
    (fun S => exists m', S = Returnstate (Vint (Int.repr (vmis_m X sch aa al ha hl))) k m' /\
       Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk A1 A2 A3 R1 R2 R0 (V1 & V2 & V3) (W1 & W2 & W3) VS H.
  assert (Hm : minv m (fun _ _ => False)
                 ([mb ps bsc osc (cmv (isto bs bo sch)); mb pa ba oa (cmv (istc bs (bo + aa) al));
                   mb ph bh oh (cmv (istc bs (bo + ha) hl)); mb q bs bo (map Byte X)] ++ g2_regions) m)
    by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & (HX2 & (HX3 & _) & _) & _) & _).
  unfold g2_regions in Hm; cbn [app map lits2] in Hm.
  destruct sch as [[sa sl]|]; cbn [isto] in *; unfold istc, null_ist in *;
    [destruct VS as (S1 & S2 & S3)|].
  all: setup_callee.
  all: vc_run Hk.
  all: unfold vmis_m; model_dec.
  all: fin_ro Hk.
Qed.
