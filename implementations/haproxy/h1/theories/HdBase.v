(** * Header labels: the shared invariant and tactics *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach MachH Lbl RqBase.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Lemma isupper_spec k m c :
  is_call_cont k -> 0 <= c <= 255 ->
  reaches (Callstate (Internal f_isupper) [Vint (Int.repr c)] k m)
    (fun S => exists m', S = Returnstate (Vint (if isupper_z c then Int.one else Int.zero)) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk Hc. fn_enter Hk. repeat step. split_if; repeat step.
  all: intros _; exists m;
    (split; [rewrite (call_cont_is _ Hk) | apply Mem.unchanged_on_refl]);
    unfold isupper_z; repeat match goal with |- context [?a <=? ?b] => destruct (Z.leb_spec a b) | |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
    simpl; try reflexivity; lia.
Qed.

(** [hdr[i]]: name and value. *)
Section HD.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop) (Rother : list massert).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int).
Variables (hb : block) (ho : Z).
Variable rules : int.
Variables (sk : Z) (sl0 : sls).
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

Definition hdr_cells (h : hdrent) : list cell :=
  let '(np, nl, vp, vl) := h in ist_v bb so np nl ++ ist_v bb so vp vl.
Definition hdrs_c (l : list hdrent) : list cell := flat_map hdr_cells l.

Definition h1cH (fl : int) (cl bl : int64) : list cell :=
  [(Mint32, Vint h_state); (Mint32, Vint fl); (Mint64, Vlong cl); (Mint64, Vlong bl);
   (Mint32, Vint h_next); (Mint32, Vint h_ec); (Mint32, Vint (Int.repr (-2))); (Mint32, Vint h_es)].

Definition TLH (s : hs) : list (ident * val) :=
  [(_ptr, Pb (hpi s)); (_start, Pb sk); (_skip, Vint (Int.repr sk)); (_sol, Vint (Int.repr (hsol s)));
   (_col, Vint (Int.repr (hcol s))); (_eol, Vint (Int.repr (heol s))); (_sov, Vint (Int.repr (hsov s)));
   (_hdr_count, Vint (Int.repr (hhc s))); (_state, Vint (Int.repr (hst s))); (_end, Pb (nb x));
   (_hdr, Vptr hb (Ptrofs.repr ho)); (_hdr_num, Vint hnum); (_h1m__1, Vptr bm (Ptrofs.repr om)); (_slp, vslp);
   (_skip_update, Vint Int.zero); (_restarting, Vint Int.zero); (_host_idx, Vint (Int.repr (hidx s)))].

Definition RPH (s : hs) (c26 : list cell) (ht : list memval) : list massert :=
  [mb Freeable (bf _sl) 0 (cmv (slc bb so sl0)); mb Freeable (bf __res__26) 0 (cmv c26);
   mb pbuf bb so (map Byte x); mb Writable bm om (cmv (h1cH (hflags s) (hcl s) (hbl s)));
   mb Writable b_hdng 0 (cmv (hdng_c rules (hfound s) (hfixed s)));
   mb Readable b_cc 0 cc_mv; mb Readable b_km 0 (cmv km_cells);
   mb Writable hb ho (cmv (hdrs_c (hl s)) ++ ht)] ++ lit_regions.

Definition RELH (s : hs) (le : temp_env) (m : mem) : Prop :=
  temps le (TLH s) /\
  exists c26 ht, minv m0 fpw (RPH s c26 ht ++ Rother) m /\ length (cmv c26) = 16%nat /\
    Z.of_nat (length ht) = 32 * (Int.unsigned hnum - hhc s).

Definition WFH (s : hs) : Prop :=
  0 <= sk <= hpi s /\ hpi s < nb x /\ 0 <= hst s <= 30 /\
  0 <= hsol s <= nb x /\ 0 <= hcol s <= nb x /\ 0 <= hsov s <= nb x /\ 0 <= heol s <= nb x /\
  0 <= hhc s <= Int.unsigned hnum /\ -1 <= hidx s < Int.unsigned hnum.

(** [S] is at label [l]: either a [goto l] about to jump, or the state the
    jump lands in (reached by falling through into the label). *)
Definition atl (l : ident) (S : state) (le : temp_env) (m : mem) : Prop :=
  exists s1 k1, find_label l (fn_body fmain) kc = Some (s1, k1) /\
    (S = State fmain s1 k1 e le m \/
     exists k', call_cont k' = kc /\ S = State fmain (Sgoto l) k' e le m).

Lemma reaches_atl l S le m (P : state -> Prop) :
  atl l S le m ->
  (forall s1 k1, find_label l (fn_body fmain) kc = Some (s1, k1) -> reaches (State fmain s1 k1 e le m) P) ->
  reaches S P.
Proof.
  intros (s1 & k1 & E & [-> | (k' & Hk & ->)]) H.
  - apply H; exact E.
  - apply Lbl.r_goto; rewrite Hk; [eexists; exact E | exact H].
Qed.

Definition POSTH (r : hlbl * hs) (S : state) : Prop :=
  match r with
  | (HUnsup, _) => True
  | (L', s') => exists le' m', atl (hlbl_id L') S le' m' /\ RELH s' le' m'
  end.

End HD.

Ltac enter_hlbl :=
  let Hk := fresh "Hk" in let Hw := fresh "Hw" in let HL := fresh "HL" in let c26 := fresh "c26" in
  let ht := fresh "ht" in let Hc26 := fresh "Hc26" in let Hht := fresh "Hht" in let Hm := fresh "Hm" in
  let Hat := fresh "Hat" in
  intros Hat Hw [HL (c26 & ht & Hm & Hc26 & Hht)]; cbn [hlbl_id] in Hat;
  eapply reaches_atl; [exact Hat|]; clear Hat; at_label;
  unfold TLH in HL; unfold RPH in Hm; cbn [app lit_regions map km_tab] in Hm;
  destruct Hw as (?Hw1 & ?Hw2 & ?Hw3 & ?Hw4 & ?Hw5 & ?Hw6 & ?Hw7 & ?Hw8 & ?Hw9);
  lazymatch goal with Hbuf : 0 <= _ /\ _ + nb _ < Ptrofs.modulus |- _ => pose proof Hbuf as [?Hb1 ?Hb2] end;
  lazymatch goal with Hom : 0 <= _ /\ _ + 40 < Ptrofs.modulus /\ (8 | _) |- _ => pose proof Hom as (?Ho1 & ?Ho2 & ?Ho3) end; unfold nb in *;
  cbv [hstep hval2 heat hharden sgn bat].

(** Labels at which a run stops when the code falls through into them. *)
Ltac at_bnd :=
  lazymatch goal with
  | |- reaches (State _ (Slabel _http_msg_complete_header _) _ _ _ _) _ => apply r_label
  end.

Ltac fin_hlabel :=
  try at_bnd; apply reaches_now;
  lazymatch goal with |- _ ?S => let SS := fresh "SS" in set (SS := S) end;
  unfold nb, cls, bat in *;
  cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl
       hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd heat];
  do 2 (use_conds;
    cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl
         hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd heat];
    mod_facts; decide_conds; cbn [negb andb orb];
    repeat (match goal with Hp : harden ?a ?b ?c ?d = _ |- context [harden ?a ?b ?c ?d] => rewrite Hp end);
    cbn [hharden snd];
    try (match goal with
         | H : true = false |- _ => exfalso; exact (Bool.diff_true_false H)
         | H : false = true |- _ => exfalso; exact (Bool.diff_false_true H) end));
  lazymatch goal with SS := _ |- _ => subst SS end;
  cbn [negb andb orb POSTH heat hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd hlbl_id];
  first [exact I |
  do 2 eexists; split;
  [ unfold atl; do 2 eexists;
    first
      [ split; [| left; reflexivity]; vm_compute; reflexivity
      | split; [vm_compute; reflexivity | right; eexists; split; [|reflexivity];
          cbn [call_cont]; first [assumption | apply call_cont_is; assumption]] ]
  | ];
  unfold RELH;
  lazymatch goal with |- temps ?le _ /\ _ => lazymatch goal with H : temps le _ |- _ =>
    split; [unfold TLH; cbn [hpi hsol hcol hsov heol hhc hst hidx hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd]; solve_temps H|] end end;
  do 2 eexists; split;
  [ unfold RPH; cbn [app lit_regions map km_tab hl hflags hcl hbl hfound hfixed
       hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd]; eassumption
  | split; [assumption | cbn [hhc hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd]; assumption] ] ].

(** Run straight-line code, splitting conditionals. *)
Ltac hrun := repeat (first [step | split_ifd]).

Ltac hcall :=
  first
    [ call_ro f_isupper ltac:(idtac; eapply isupper_spec; [exact I | zrng]);
      lazymatch goal with |- context [isupper_z ?c] => destruct (isupper_z c) eqn:? end
    | lazymatch goal with Hfp : forall o, 0 <= o < 12 -> _ 97%positive o |- _ => call_harden Hfp end;
      lazymatch goal with H : minv _ _ _ _ |- _ => lazymatch type of H with context [harden ?a ?b ?c ?d] =>
        let fo := fresh "fo" in let fx := fresh "fx" in let r := fresh "r" in
        destruct (harden a b c d) as [[fo fx] r] eqn:?; cbn [snd] in * end end ].

Ltac hrun2 := repeat (first [at_bnd; fail 1 | step | hcall | split_ifd]).
Ltac hstop := try (at_bnd).
