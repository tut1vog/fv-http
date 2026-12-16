(** * Request-line labels: the shared invariant and tactics *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach Lbl.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Lemma temps_weaken le L L2 :
  temps le L -> Forall (fun p => assoc (fst p) L = Some (snd p)) L2 -> temps le L2.
Proof.
  intros H HF id v E. apply H. induction HF as [|[i w] L2 Hp _ IH]; simpl in *; [discriminate|].
  destruct (Pos.eqb id i) eqn:Ei; [|apply IH, E]. apply Pos.eqb_eq in Ei. subst. inversion E; subst. exact Hp.
Qed.

Ltac solve_assoc :=
  cbn [fst snd assoc];
  repeat (match goal with |- context [Pos.eqb ?a ?b] =>
            let r := eval vm_compute in (Pos.eqb a b) in change (Pos.eqb a b) with r end; cbn iota);
  first [ reflexivity | repeat f_equal; lia ].

Ltac solve_temps HL :=
  apply (temps_weaken _ _ _ HL); repeat (apply Forall_cons; [solve_assoc|]); apply Forall_nil.

Ltac decide_conds :=
  repeat match goal with
  | |- context [?a <? ?b] =>
      first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia]
  | |- context [?a <=? ?b] =>
      first [rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia]
  | |- context [?a =? ?b] =>
      first [rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia]
  end.

Lemma negb_eq_true c : negb c = true -> c = false. Proof. destruct c; auto. Qed.
Lemma negb_eq_false c : negb c = false -> c = true. Proof. destruct c; auto. Qed.

Ltac use_conds :=
  repeat match goal with
  | H : negb _ = true |- _ => apply negb_eq_true in H
  | H : negb _ = false |- _ => apply negb_eq_false in H
  end;
  repeat (match goal with
  | H : ?c = true |- context [?c] => rewrite H
  | H : ?c = false |- context [?c] => rewrite H
  end; cbn [negb andb orb]).

Lemma seps1 m X : m |= X -> m |= seps [X].
Proof. intros H. simpl. split; [exact H|split; [exact I|intros b o _ []]]. Qed.

Ltac call_ro fdef spec_tac :=
  lazymatch goal with Hm : minv _ _ _ ?mm, HL : temps ?le _ |- reaches (State _ (Scall _ _ _) _ _ ?le ?mm) _ =>
  eapply r_call_spec with (fd := Internal fdef);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; spec_tac
  | let v := fresh "v" in let m' := fresh "m" in let Hu := fresh "Hu" in let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [-> Hu] le' HL'; cbn [opt_upd] in HL'; norm_temps HL';
    let Hm' := fresh "Hm" in pose proof (minv_ro _ _ _ _ _ Hm Hu) as Hm'; clear Hm Hu HL ]
  end.

Ltac call_harden Hfp :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _ |- reaches (State _ (Scall _ _ _) _ _ ?le ?mm) _ =>
  let i := find_mb R constr:(97%positive) O in
  lazymatch i with (?n, _) =>
  eapply r_call_spec with (fd := Internal f_http_harden_fn);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; eapply harden_spec; [exact I | apply seps1; exact (seps_nth _ _ n _ (minv_seps _ _ _ _ Hm) eq_refl)]
  | let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
    let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [-> [Hs Hu]] le' HL'; cbn [opt_upd] in HL'; norm_temps HL';
    let Hm' := fresh "Hm" in
    pose proof (minv_call_nth _ _ _ _ _ n _ _ Hm eq_refl Hs) as Hm';
    clear Hm Hs HL;
    lazymatch type of Hm' with ?A -> ?B -> ?C -> _ =>
      specialize (Hm' ltac:(apply fp_mb; destruct (harden _ _ _ _) as [[? ?] ?]; reflexivity) Hu);
      specialize (Hm' ltac:(intros ?b ?o [? ?Ho] _; subst; apply Hfp; rewrite cmv_length in Ho; simpl in Ho; lia)); clear Hu end;
    cbn [set_nth] in Hm' ]
  end end.

Lemma mb_slice m p b o (y : list byte) a l :
  m |= mb p b o (map Byte y) -> 0 <= a -> 0 <= l -> a + l <= Z.of_nat (length y) ->
  m |= mb p b (o + a) (map Byte (firstn (Z.to_nat l) (skipn (Z.to_nat a) y))).
Proof.
  intros H Ha Hl Hal.
  rewrite <- (firstn_skipn (Z.to_nat a) y) in H.
  rewrite <- (firstn_skipn (Z.to_nat l) (skipn (Z.to_nat a) y)) in H.
  rewrite !map_app in H. apply mb_sub in H.
  rewrite length_map, length_firstn in H. replace (Z.of_nat (Nat.min (Z.to_nat a) (length y))) with a in H by lia.
  exact H.
Qed.

Lemma seps_mid m L1 L2 L3 : m |= seps (L1 ++ L2 ++ L3) -> m |= seps L2.
Proof.
  intros H. apply seps_app in H. apply sep_proj2 in H. apply seps_app in H. exact (sep_proj1 _ _ _ H).
Qed.

Section RQ.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop) (Rother : list massert).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vhdr vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int) (h_cl h_bl : int64).
Variable rules : int.
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hbuf : 0 <= so /\ so + nb x < Ptrofs.modulus.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
Hypothesis Hfp_hdng : forall o, 0 <= o < 12 -> fpw b_hdng o.
Hypothesis Hxlen : nb x <= Int.max_signed.
Hypothesis Hfr_sl : ~ Mem.valid_block m0 (bf _sl).
Hypothesis Hfr_26 : ~ Mem.valid_block m0 (bf __res__26).

Notation e := (env_of bf).
Notation Pb o := (Vptr bb (Ptrofs.repr (so + o))).
Definition ist_v (p l : Z) : list cell := [(Mptr, Pb p); (Mint64, Vlong (Int64.repr l))].
(** [sl.rq.meth]: the 16-bit zero left by [sl.st.status = 0], or the
    method once found.  Always a cons, so that splitting before it
    computes with [mo] unknown. *)
Definition methc (mo : option Z) : list cell :=
  (match mo with None => Mint16unsigned | Some _ => Mint32 end,
   match mo with None => Vint Int.zero | Some z => Vint (Int.repr z) end)
  :: repeat (Mint8unsigned, Vundef) (match mo with None => 6 | Some _ => 4 end).
Definition slc (l : sls) : list cell := ist_v (mp l) (ml l) ++ ist_v (up l) (ul l) ++ ist_v (vp l) (vl l) ++ methc (meth l).
Definition h1c (fl : int) : list cell :=
  [(Mint32, Vint h_state); (Mint32, Vint fl); (Mint64, Vlong h_cl); (Mint64, Vlong h_bl);
   (Mint32, Vint h_next); (Mint32, Vint h_ec); (Mint32, Vint (Int.repr (-2))); (Mint32, Vint h_es)].

Definition TL (s : rq) : list (ident * val) :=
  [(_ptr, Pb (pi s)); (_start, Pb (sk s)); (_skip, Vint (Int.repr (sk s))); (_sol, Vint (Int.repr (sol s)));
   (_hdr_count, Vint (Int.repr (hc s))); (_state, Vint (Int.repr (st s))); (_end, Pb (nb x));
   (_hdr, vhdr); (_hdr_num, Vint hnum); (_h1m__1, Vptr bm (Ptrofs.repr om)); (_slp, vslp);
   (_skip_update, Vint Int.zero); (_restarting, Vint Int.zero); (_host_idx, Vint Int.mone);
   (_col, Vint Int.zero); (_eol, Vint Int.zero); (_sov, Vint Int.zero)].

Definition RP (s : rq) (c26 : list cell) : list massert :=
  [mb Freeable (bf _sl) 0 (cmv (slc (sl s))); mb Freeable (bf __res__26) 0 (cmv c26);
   mb pbuf bb so (map Byte x); mb Writable bm om (cmv (h1c (flags s)));
   mb Writable b_hdng 0 (cmv (hdng_c rules (found s) (fixed s)));
   mb Readable b_cc 0 cc_mv; mb Readable b_km 0 (cmv km_cells)] ++ lit_regions.

Definition REL (s : rq) (le : temp_env) (m : mem) : Prop :=
  temps le (TL s) /\ exists c26, length (cmv c26) = 16%nat /\ minv m0 fpw (RP s c26 ++ Rother) m.

Definition WF (s : rq) : Prop :=
  0 <= sk s <= pi s /\ pi s < nb x /\ 0 <= st s <= 30 /\ 0 <= sol s <= nb x /\ 0 <= hc s <= 1000 /\
  0 <= mp (sl s) /\ 0 <= ml (sl s) /\ mp (sl s) + ml (sl s) <= nb x /\
  0 <= up (sl s) /\ 0 <= ul (sl s) /\ up (sl s) + ul (sl s) <= nb x /\
  0 <= vp (sl s) /\ 0 <= vl (sl s) /\ vp (sl s) + vl (sl s) <= pi s.

Lemma fhm_sub k m q o v a l :
  is_call_cont k -> m |= mb q bb so (map Byte x) -> nb x <= Int.max_signed -> 0 <= a -> 0 <= l -> a + l <= nb x ->
  m |= seps (mb Readable b_km 0 (cmv km_cells) :: lit_regions) ->
  v = Int.repr l -> o = so + a ->
  reaches (Callstate (Internal f_find_http_meth) [Vptr bb (Ptrofs.repr o); Vint v] k m)
    (fun S => exists m', S = Returnstate (Vint (Int.repr (fmeth (sub x a l)))) k m' /\ Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk Hb Hxl Ha Hl Hal Hg -> ->. unfold nb in *.
  assert (E : Z.of_nat (length (sub x a l)) = l).
  { unfold sub. rewrite length_firstn, length_skipn. lia. }
  rewrite <- E at 1. apply (find_http_meth_spec _ _ _ _ _ q); [exact Hk | | rewrite E; lia | exact Hg].
  apply mb_slice; assumption.
Qed.

Definition POST (r : lbl * rq) (S : state) : Prop :=
  match r with
  | (Unsup, _) => True
  | (L', s') => exists k' le' m', S = State fmain (Sgoto (lbl_id L')) k' e le' m' /\ call_cont k' = kc /\ REL s' le' m'
  end.

End RQ.

Ltac fhm_tac Rother ar lr :=
  lazymatch goal with Hm : minv _ _ _ _ |- _ =>
  eapply fhm_sub with (a := ar) (l := lr);
        [ exact I | exact (seps_nth _ _ 2 _ (minv_seps _ _ _ _ Hm) eq_refl) | unfold nb; lia | lia | lia | unfold nb; lia
        | exact (seps_mid _ [_;_;_;_;_;_] (mb Readable b_km 0 (cmv km_cells) :: lit_regions) Rother (minv_seps _ _ _ _ Hm))
        | vnorm; f_equal; lia | first [reflexivity | lia] ] end.

Ltac call_ist2 :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _, Hc : length (cmv ?c) = 16%nat
      |- reaches (State _ (Scall _ _ _) _ _ ?le ?mm) _ =>
  let bf := lazymatch R with mb _ (?bfun _sl) _ _ :: _ => bfun end in
  let i := find_mb R constr:(bf __res__26) O in
  lazymatch i with (?n, mb ?pp _ _ _) =>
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
    specialize (Hm' ltac:(intros ?b ?o [? _] Hv; subst; contradiction)); clear Hu;
    cbn [set_nth] in Hm'; clear Hc; vnorm_in Hm';
    lazymatch type of Hm' with context [mb _ (_ __res__26) _ (cmv ?c')] =>
      assert (length (cmv c') = 16%nat) by reflexivity end ]
  end end.

Ltac enter_lbl :=
  let Hk := fresh "Hk" in let Hw := fresh "Hw" in let HL := fresh "HL" in let c26 := fresh "c26" in
  let Hc26 := fresh "Hc26" in let Hm := fresh "Hm" in
  intros Hk Hw [HL (c26 & Hc26 & Hm)]; cbn [lbl_id];
  eapply r_goto; [cbn [call_cont]; rewrite Hk; eexists; vm_compute; reflexivity|]; rewrite Hk; at_label;
  unfold TL in HL; unfold RP in Hm; cbn [app lit_regions map km_tab] in Hm;
  destruct Hw as (?Hw1 & ?Hw2 & ?Hw3 & ?Hw4 & ?Hw5 & ?Hw6 & ?Hw7 & ?Hw8 & ?Hw9 & ?Hw10 & ?Hw11 & ?Hw12 & ?Hw13 & ?Hw14);
  lazymatch goal with Hbuf : 0 <= _ /\ _ + nb _ < Ptrofs.modulus |- _ => pose proof Hbuf as [?Hb1 ?Hb2] end;
  lazymatch goal with Hom : 0 <= _ /\ _ + 40 < Ptrofs.modulus /\ (8 | _) |- _ => pose proof Hom as (?Ho1 & ?Ho2 & ?Ho3) end; unfold nb in *;
  cbv [rstep eat sgn bat rquri2 rqline_eol].

Ltac fin_label :=
  apply reaches_now;
  lazymatch goal with |- _ ?S => let SS := fresh "SS" in set (SS := S) end;
  unfold nb, cls, bat in *;
  cbn [pi sk sol hc st sl flags found fixed set_pi set_st set_sl set_sol set_flags set_hd eat
       sl_m sl_u sl_v sl_meth mp ml up ul vp vl meth];
  do 2 (use_conds;
    cbn [pi sk sol hc st sl flags found fixed set_pi set_st set_sl set_sol set_flags set_hd eat
         sl_m sl_u sl_v sl_meth mp ml up ul vp vl meth];
    mod_facts; decide_conds; cbn [negb andb orb]);
  lazymatch goal with SS := _ |- _ => subst SS end;
  cbn [negb andb orb POST eat set_st set_pi set_sl set_sol set_flags set_hd lbl_id];
  first [exact I |
  do 3 eexists; split; [reflexivity | split; [cbn [call_cont]; first [assumption | apply call_cont_is; assumption]|]];
  unfold REL;
  lazymatch goal with |- temps ?le _ /\ _ => lazymatch goal with H : temps le _ |- _ =>
    split; [unfold TL; cbn [pi sk sol hc st set_pi set_st set_sl set_sol set_flags set_hd]; solve_temps H|] end end;
  lazymatch goal with Hc : length (cmv ?c) = 16%nat |- _ => exists c; split; [exact Hc|] end;
  unfold RP; cbn [app lit_regions map km_tab sl flags found fixed set_pi set_st set_sl set_sol set_flags set_hd];
  assumption ].


(** Run straight-line code, splitting conditionals and stepping over [ist2]. *)
Ltac run := repeat (first [step | call_ist2 | split_ifd]).
