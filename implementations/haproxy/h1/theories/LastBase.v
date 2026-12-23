(** * [http_msg_last_lf]: invariants at the exits and the block after the URI checks *)
From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach MachH Lbl RqBase HdBase MachC HdCBase SetHdr HdC HdC2 UriM MachL Locs.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Definition lf_tail : statement := (Ssequence (Sset _state (Econst_int (Int.repr 27) tint)) (Ssequence (Ssequence (Sset _t'170 (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint)) (Sifthenelse (Ebinop Oand (Etempvar _t'170 tuint) (Econst_int (Int.repr 512) tint) tuint) (Ssequence (Ssequence (Sset _t'173 (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint)) (Sifthenelse (Ebinop Oand (Etempvar _t'173 tuint) (Econst_int (Int.repr 1) tint) tuint) (Ssequence (Ssequence (Scall (Some _t'154) (Evar _http_harden_fn (Tfunction (tuint :: nil) tint cc_default)) ((Econst_int (Int.repr 2048) tint) :: nil)) (Sifthenelse (Etempvar _t'154 tint) (Sgoto _http_msg_invalid) Sskip)) (Ssequence (Ssequence (Sset _t'177 (Evar _h1_do_not_close_on_insecure_t_e tint)) (Sifthenelse (Eunop Onotbool (Etempvar _t'177 tint) tint) (Ssequence (Sset _t'178 (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint)) (Sassign (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint) (Ebinop Oor (Etempvar _t'178 tuint) (Econst_int (Int.repr 32) tint) tuint))) Sskip)) (Ssequence (Ssequence (Sset _t'176 (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint)) (Sassign (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint) (Ebinop Oand (Etempvar _t'176 tuint) (Eunop Onotint (Econst_int (Int.repr 1) tint) tint) tuint))) (Ssequence (Ssequence (Ssequence (Sset _t'155 (Ecast (Econst_int (Int.repr 0) tint) tulong)) (Sassign (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _body_len tulong) (Etempvar _t'155 tulong))) (Sassign (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _curr_len tulong) (Etempvar _t'155 tulong))) (Ssequence (Ssequence (Scall None (Evar _ist2 (Tfunction ((tptr (Tstruct _ist noattr)) :: (tptr tvoid) :: tulong :: nil) tvoid {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|})) ((Eaddrof (Evar __res (Tstruct _ist noattr)) (tptr (Tstruct _ist noattr))) :: (Evar ___stringlit_23 (tarray tschar 15)) :: (Ebinop Osub (Esizeof (tarray tschar 15) tulong) (Econst_int (Int.repr 1) tint) tulong) :: nil)) (Scall (Some _t'156) (Evar _http_del_hdr (Tfunction ((tptr (Tstruct _http_hdr noattr)) :: (Tstruct _ist noattr) :: nil) tint cc_default)) ((Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) :: (Evar __res (Tstruct _ist noattr)) :: nil))) (Sset _hdr_count (Etempvar _t'156 tint))))))) (Ssequence (Sset _t'174 (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint)) (Sifthenelse (Eunop Onotbool (Ebinop Oand (Etempvar _t'174 tuint) (Econst_int (Int.repr 16) tint) tuint) tint) (Ssequence (Sset _t'175 (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint)) (Sassign (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint) (Ebinop Oor (Etempvar _t'175 tuint) (Econst_int (Int.repr 32) tint) tuint))) Sskip)))) (Ssequence (Sset _t'171 (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint)) (Sifthenelse (Ebinop Oand (Etempvar _t'171 tuint) (Econst_int (Int.repr 2) tint) tuint) (Sset _state (Econst_int (Int.repr 26) tint)) (Ssequence (Sset _t'172 (Efield (Ederef (Etempvar _h1m__1 (tptr (Tstruct _h1m noattr))) (Tstruct _h1m noattr)) _flags tuint)) (Sifthenelse (Eunop Onotbool (Ebinop Oand (Etempvar _t'172 tuint) (Econst_int (Int.repr 4) tint) tuint) tint) (Sgoto _http_msg_invalid) Sskip))))) Sskip)) Sbreak)).

Section LB.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z).
Variables (vslp : val) (bm : block) (om : Z) (h_state h_next h_ec h_es : int).
Variables (hb : block) (ho : Z).
Variable rules : int.
Variables (sk : Z) (sl0 : sls).
(** The caller's regions and the locals the block does not touch: kept
    at every exit, so that the function can free its locals. *)
Variable Rk : list massert.
(** The buffer: kept too, so that the caller knows what it holds. *)
Variable Bf : massert.
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
Hypothesis Hfp_hdng : forall o, 0 <= o < 12 -> fpw b_hdng o.

Local Notation e := (env_of bf).
Local Notation Pb o := (Vptr bb (Ptrofs.repr (so + o))).
Local Notation atl := (HdBase.atl kc bf).
Local Notation h1cH := (HdBase.h1cH h_state h_next h_ec h_es).

(** What the exit labels read. *)
Definition TLX (s : hs) : list (ident * val) :=
  [(_ptr, Pb (hpi s)); (_start, Pb sk); (_skip, Vint (Int.repr sk)); (_state, Vint (Int.repr (hst s)));
   (_h1m__1, Vptr bm (Ptrofs.repr om)); (_slp, vslp); (_skip_update, Vint Int.zero)].

Definition RELX (s : hs) (le : temp_env) (m : mem) : Prop :=
  temps le (TLX s) /\ exists R, minv m0 fpw (mb Freeable (bf _sl) 0 (cmv (slc bb so sl0)) ::
                                         mb Writable bm om (cmv (h1cH (hflags s) (hcl s) (hbl s))) :: R ++ Rk) m /\
                         locs bf R /\ In Bf R.

(** The header table at the end. *)
Definition ent_c (en : ent) : list cell :=
  match en with
  | EBuf h => HdBase.hdr_cells bb so h
  | EHost vp vl => istc 26%positive 0 4 ++ ist_v bb so vp vl
  | ETerm np => ist_v bb so (sk + np) 0 ++ istc 47%positive 0 0
  end.
Definition tbl_c (tbl : list ent) : list cell := flat_map ent_c tbl.

Definition RELD (s : hs) (tbl : list ent) (le : temp_env) (m : mem) : Prop :=
  temps le (TLX s) /\ exists R ht, minv m0 fpw (mb Freeable (bf _sl) 0 (cmv (slc bb so sl0)) ::
                                            mb Writable bm om (cmv (h1cH (hflags s) (hcl s) (hbl s))) ::
                                            mb Writable hb ho (cmv (tbl_c tbl) ++ ht) :: R ++ Rk) m /\
                            locs bf R /\ In Bf R.

Definition POSTL (k : cont) (r : lres) (S : state) : Prop :=
  match r with
  | LOut L s' => exists le' m', atl (hlbl_id L) S le' m' /\ RELX s' le' m'
  | LUnsup => True
  | LDone st s' tbl => exists le' m', S = State fmain Sbreak k e le' m' /\ RELD (hset_st s' st) tbl le' m'
  end.


(** [F] without its tail [Rk]. *)
Ltac strip_tl F Rk :=
  lazymatch F with
  | Rk => constr:(@nil massert)
  | ?l ++ Rk => l
  | ?a :: ?F' => let r := strip_tl F' Rk in constr:(a :: r)
  end.

Ltac hs_simpl2 := cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl
  hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd hset_fl hset_len hset_idx hset_hl hset_hc hadd hlbl_id] in *.

Ltac relx_tac :=
  lazymatch goal with |- _ ?mm => lazymatch goal with Hm : minv _ _ _ mm |- _ => try unfold HdBase.h1cH in Hm end end;
  lazymatch goal with |- _ ?s ?le ?mm => lazymatch goal with Hm : minv _ _ ?R mm, HL : temps le _ |- _ =>
  unfold RELX; try unfold HdBase.h1cH; hs_simpl2; split; [unfold TLX; hs_simpl2; solve_temps HL|];
  try (lazymatch goal with |- exists _, minv _ _ (_ :: mb ?p ?bm ?om ?X :: _) _ /\ _ => lazymatch R with context [mb p bm om ?Y] => change X with Y end end);
  try (lazymatch goal with |- exists _ _, minv _ _ (_ :: mb ?p ?bm ?om ?X :: _) _ /\ _ => lazymatch R with context [mb p bm om ?Y] => change X with Y end end);
  lazymatch goal with |- exists F, minv _ _ (?a :: ?b :: F ++ ?Rk) _ /\ _ =>
    let F := rm_all constr:([a; b]) R in let F0 := strip_tl F Rk in
    exists F0; split; [eapply minv_perm; [|exact Hm]; cbn [app]; perm_solve | split; [locs_tac | keep_tac]] end end end.

Ltac reld_tac :=
  lazymatch goal with |- _ ?mm => lazymatch goal with Hm : minv _ _ _ mm |- _ => try unfold HdBase.h1cH in Hm end end;
  lazymatch goal with |- _ ?s ?t ?le ?mm => lazymatch goal with Hm : minv _ _ ?R mm, HL : temps le _ |- _ =>
  unfold RELD; try unfold HdBase.h1cH; hs_simpl2; split; [unfold TLX; hs_simpl2; solve_temps HL|];
  try (lazymatch goal with |- exists _, minv _ _ (_ :: mb ?p ?bm ?om ?X :: _) _ /\ _ => lazymatch R with context [mb p bm om ?Y] => change X with Y end end);
  try (lazymatch goal with |- exists _ _, minv _ _ (_ :: mb ?p ?bm ?om ?X :: _) _ /\ _ => lazymatch R with context [mb p bm om ?Y] => change X with Y end end);
  lazymatch goal with |- exists F ht, minv _ _ (?a :: ?b :: mb ?p ?hb ?ho (cmv ?tb ++ _) :: F ++ ?Rk) _ /\ _ =>
    lazymatch R with context [mb p hb ho (cmv tb ++ ?ht)] =>
    let F := rm_all constr:([a; b; mb p hb ho (cmv tb ++ ht)]) R in let F0 := strip_tl F Rk in
    exists F0, ht; split; [eapply minv_perm; [|exact Hm]; cbn [app]; perm_solve | split; [locs_tac | keep_tac]] end end end end.

Ltac fin_pre :=
  apply reaches_now;
  lazymatch goal with |- _ ?S => let SS := fresh "SS" in set (SS := S) end;
  unfold iand in *; hs_simpl2;
  do 2 (use_conds; hs_simpl2; decide_conds; cbn [negb andb orb];
    repeat (match goal with Hp : harden ?a ?b ?c ?d = _ |- context [harden ?a ?b ?c ?d] => rewrite Hp end);
    cbn [snd negb];
    try (match goal with
         | H : true = false |- _ => exfalso; exact (Bool.diff_true_false H)
         | H : false = true |- _ => exfalso; exact (Bool.diff_false_true H) end));
  lazymatch goal with SS := _ |- _ => subst SS end;
  cbn [POSTL hlbl_id].
Ltac fin_post Hk :=
  first
    [ exact I
    | do 2 eexists; split;
      [ unfold HdBase.atl; do 2 eexists; split; [vm_compute; reflexivity | right; eexists; split; [|reflexivity]; cbn [call_cont]; exact Hk]
      | hs_simpl2; relx_tac ]
    | do 2 eexists; split; [reflexivity | hs_simpl2; reld_tac ] ].

Lemma iand_or32_4 f : Int.and (Int.or f (Int.repr 32)) (Int.repr 4) = Int.and f (Int.repr 4).
Proof. rewrite Int.and_or_distrib_l. change (Int.and (Int.repr 32) (Int.repr 4)) with Int.zero. apply Int.or_zero. Qed.

Lemma tail_ok s tbl k le m R ht :
  call_cont k = kc -> iand (hflags s) 4 = false ->
  temps le (TLX s) ->
  minv m0 fpw (mb Freeable (bf _sl) 0 (cmv (slc bb so sl0)) ::
               mb Writable bm om (cmv (h1cH (hflags s) (hcl s) (hbl s))) ::
               mb Writable hb ho (cmv (tbl_c tbl) ++ ht) ::
               mb Writable b_hdng 0 (cmv (hdng_c rules (hfound s) (hfixed s))) :: R ++ Rk) m ->
  locs bf R -> In Bf R ->
  reaches (State fmain lf_tail k e le m) (POSTL k (ltail rules s tbl)).
Proof.
  intros Hk H4 HL Hm Hloc Hbf. unfold TLX in HL. unfold iand in H4. pose proof Hom as (Ho1 & Ho2 & Ho3).
  unfold lf_tail, ltail, hharden.
  hrun2.
  all: rewrite ?iand_or32_4 in *.
  all: fin_pre.
  all: try fin_post Hk.
  all: try congruence.
Qed.

End LB.

(** [http_set_hdr(hdr + i, n, v)] for any index expression and any two
    [struct ist] locals: slot [i] of the table gets the two pointers. *)
Lemma sethdr_gen (bf : ident -> block) m0 fpw hb ho k le L m F (P : state -> Prop) (pre : list cell) ht n ei nid vid
    pn pv nb no nl vb vo vl :
  temps le L -> assoc _hdr L = Some (Vptr hb (Ptrofs.repr ho)) ->
  (forall mm, eval_expr ge (env_of bf) le mm ei (Vint (Int.repr n))) -> typeof ei = tuint ->
  length (cmv pre) = Z.to_nat (32 * n) -> 0 <= n <= Int.max_unsigned ->
  (8 | ho) -> Mem.valid_block m0 hb -> ~ Mem.valid_block m0 (bf nid) -> ~ Mem.valid_block m0 (bf vid) ->
  (env_of bf) ! nid = Some (bf nid, Tstruct _ist noattr) -> (env_of bf) ! vid = Some (bf vid, Tstruct _ist noattr) ->
  (forall o, ho <= o < ho + Z.of_nat (length (cmv pre ++ ht)) -> fpw hb o) ->
  (32 <= length ht)%nat ->
  minv m0 fpw (mb Writable hb ho (cmv pre ++ ht) ::
               mb pn (bf nid) 0 (cmv [(Mptr, Vptr nb no); (Mint64, Vlong nl)]) ::
               mb pv (bf vid) 0 (cmv [(Mptr, Vptr vb vo); (Mint64, Vlong vl)]) :: F) m ->
  (forall le' m', temps le' L ->
     minv m0 fpw (mb Writable hb ho (cmv (pre ++ [(Mptr, Vptr nb no); (Mint64, Vlong nl); (Mptr, Vptr vb vo); (Mint64, Vlong vl)]) ++ skipn 32 ht) ::
               mb pn (bf nid) 0 (cmv [(Mptr, Vptr nb no); (Mint64, Vlong nl)]) ::
               mb pv (bf vid) 0 (cmv [(Mptr, Vptr vb vo); (Mint64, Vlong vl)]) :: F) m' ->
     reaches (State fmain Sskip k (env_of bf) le' m') P) ->
  reaches (State fmain (Scall None (Evar _http_set_hdr (Tfunction ((tptr (Tstruct _http_hdr noattr)) :: (Tstruct _ist noattr) :: (Tstruct _ist noattr) :: nil) tvoid cc_default))
             ((Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) ei (tptr (Tstruct _http_hdr noattr))) ::
              (Evar nid (Tstruct _ist noattr)) :: (Evar vid (Tstruct _ist noattr)) :: nil)) k (env_of bf) le m) P.
Proof.
  intros HL Eh Hei Hty Hpre Hn Ah Vh Fn Fv En Ev Hfp H32 Hm Hk.
  pose proof (mb_bounds _ _ _ _ _ (sep_proj1 _ _ _ (minv_seps _ _ _ _ Hm))) as [B1 B2].
  rewrite length_app, Hpre in B2.
  rewrite <- (firstn_skipn 32 ht) in Hm.
  apply minv_split3 in Hm. rewrite Hpre, length_firstn in Hm.
  replace (Init.Nat.min 32 (length ht)) with 32%nat in Hm by lia.
  assert (Ea : Ptrofs.add (Ptrofs.repr ho) (Ptrofs.mul (Ptrofs.repr 32) (Ptrofs.of_intu (Int.repr n)))
               = Ptrofs.repr (ho + Z.of_nat (Z.to_nat (32 * n)))).
  { unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_intu, Ptrofs.of_int.
    rewrite Int.unsigned_repr by lia.
    rewrite (Ptrofs.unsigned_repr 32) by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
    rewrite (Ptrofs.unsigned_repr n) by (change Int.max_unsigned with 4294967295 in Hn; change Ptrofs.max_unsigned with 18446744073709551615; lia).
    rewrite (Ptrofs.unsigned_repr ho) by (unfold Ptrofs.max_unsigned; lia).
    rewrite (Ptrofs.unsigned_repr (32 * n)) by (unfold Ptrofs.max_unsigned; lia).
    f_equal; lia. }
  eapply r_call_spec with (fd := Internal f_http_set_hdr); [exact HL | reflexivity | ev | | | vm_compute; reflexivity | reflexivity | ].
  - eapply eval_Econs; [eapply eval_Ebinop; [apply eval_Etempvar; apply HL; exact Eh | apply Hei | ] | | ].
    + cbn [sem_binary_operation]. rewrite Hty. unfold sem_add; cbn [classify_add typeconv remove_attributes change_attributes].
      unfold sem_add_ptr_int. cbn. reflexivity.
    + cbn [typeof]. reflexivity.
    + eapply eval_Econs; [eapply eval_Elvalue; [eapply eval_Evar_local; exact En | apply deref_loc_copy; reflexivity] | reflexivity | ].
      eapply eval_Econs; [eapply eval_Elvalue; [eapply eval_Evar_local; exact Ev | apply deref_loc_copy; reflexivity] | reflexivity | ].
      apply eval_Enil.
  - cbn beta. match goal with |- context [Ptrofs.add (Ptrofs.repr ho) (Ptrofs.mul (Ptrofs.repr ?z) _)] =>
      replace z with 32 by (vm_compute; reflexivity) end.
    rewrite Ea.
    apply call_form.
    eapply (set_hdr_spec _ _ Writable hb (ho + Z.of_nat (Z.to_nat (32 * n))) (firstn 32 ht) pn (bf nid) 0 pv (bf vid) 0
              nb no nl vb vo vl).
    + exact I.
    + apply perm_refl.
    + rewrite length_firstn; lia.
    + apply Z.divide_add_r; [exact Ah|]. rewrite Z2Nat.id by lia. exists (4 * n). lia.
    + exists 0; reflexivity.
    + exists 0; reflexivity.
    + intro E; rewrite E in Vh; contradiction.
    + intro E; rewrite E in Vh; contradiction.
    + pre_seps Hm.
  - intros v m' [-> [Hs Hu]] le' HL'. cbn [opt_upd] in HL'.
    assert (Hp : Permutation
      (mb Writable hb ho (cmv pre) :: mb Writable hb (ho + Z.of_nat (Z.to_nat (32 * n))) (firstn 32 ht) ::
       mb Writable hb (ho + Z.of_nat (Z.to_nat (32 * n)) + Z.of_nat 32) (skipn 32 ht) ::
       mb pn (bf nid) 0 (cmv [(Mptr, Vptr nb no); (Mint64, Vlong nl)]) ::
       mb pv (bf vid) 0 (cmv [(Mptr, Vptr vb vo); (Mint64, Vlong vl)]) :: F)
      ([mb Writable hb (ho + Z.of_nat (Z.to_nat (32 * n))) (firstn 32 ht)] ++ [] ++
       (mb Writable hb ho (cmv pre) ::
       mb Writable hb (ho + Z.of_nat (Z.to_nat (32 * n)) + Z.of_nat 32) (skipn 32 ht) ::
       mb pn (bf nid) 0 (cmv [(Mptr, Vptr nb no); (Mint64, Vlong nl)]) ::
       mb pv (bf vid) 0 (cmv [(Mptr, Vptr vb vo); (Mint64, Vlong vl)]) :: F)))
      by (cbn [app]; apply perm_swap).
    pose proof (minv_call_w _ _ _ _ _ _ _ _ _ Hm Hp Hs) as Hm'.
    specialize (Hm' ltac:(apply fp_eqv_cons; [apply fp_mb; rewrite length_firstn; change (length (cmv _)) with 32%nat; lia|apply fp_eqv_nil]) Hu).
    specialize (Hm' ltac:(intros b o Hf _; cbn [seps m_footprint mb sepconj pure] in Hf;
                          destruct Hf as [[-> Ho]|[]]; apply Hfp; rewrite length_app, Hpre; rewrite length_firstn in Ho; lia)).
    clear Hm Hs Hu Hp. cbn [app] in Hm'.
    apply (minv_perm _ _ _ _ _ (perm_swap _ _ _)) in Hm'.
    apply Hk; [exact HL'|].
    rewrite cmv_app, <- app_assoc.
    apply minv_merge3; [lia | | ].
    + rewrite !length_app, Hpre, length_skipn. change (length (cmv _)) with 32%nat. lia.
    + rewrite Hpre. change (Z.of_nat (length (cmv [(Mptr, Vptr nb no); (Mint64, Vlong nl); (Mptr, Vptr vb vo); (Mint64, Vlong vl)]))) with 32. exact Hm'.
Qed.

(** [hdr[n] = hdr[n - 1]]: the 32 bytes of slot [n - 1] copied to slot [n]. *)
Lemma copy_slot (bf : ident -> block) m0 fpw hb ho k le L m R i (P' T : list cell) ht n (Pst : state -> Prop) :
  temps le L -> assoc _hdr L = Some (Vptr hb (Ptrofs.repr ho)) -> assoc _hdr_count L = Some (Vint (Int.repr n)) ->
  length (cmv P') = Z.to_nat (32 * (n - 1)) -> length (cmv T) = 32%nat -> 1 <= n <= Int.max_unsigned ->
  (8 | ho) -> 0 <= ho -> (32 <= length ht)%nat ->
  minv m0 fpw R m -> nth_error R i = Some (mb Writable hb ho (cmv (P' ++ T) ++ ht)) ->
  wr_ok m0 fpw hb (ho + 32 * n) (ho + 32 * n + 32) ->
  (forall m', minv m0 fpw (set_nth i (mb Writable hb ho (cmv (P' ++ T ++ T) ++ skipn 32 ht)) R) m' ->
              reaches (State fmain Sskip k (env_of bf) le m') Pst) ->
  reaches (State fmain (Sassign
     (Ederef (Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) (Etempvar _hdr_count tuint) (tptr (Tstruct _http_hdr noattr))) (Tstruct _http_hdr noattr))
     (Ederef (Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr)))
        (Ebinop Osub (Etempvar _hdr_count tuint) (Econst_int (Int.repr 1) tint) tuint) (tptr (Tstruct _http_hdr noattr))) (Tstruct _http_hdr noattr)))
     k (env_of bf) le m) Pst.
Proof.
  intros HL Eh Ec HP HT Hn Ah Ho H32 Hm Hi Hw Hk.
  pose proof (seps_bounds _ _ _ _ _ _ _ (minv_seps _ _ _ _ Hm) Hi) as [B1 B2].
  rewrite length_app, cmv_app, length_app, HP, HT in B2.
  assert (Hmod : Ptrofs.modulus = 18446744073709551616) by reflexivity.
  assert (Hmx : Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
  assert (Hix : Int.max_unsigned = 4294967295) by reflexivity.
  assert (Ea : forall j, 0 <= j <= n ->
     Ptrofs.add (Ptrofs.repr ho) (Ptrofs.mul (Ptrofs.repr 32) (Ptrofs.of_intu (Int.repr j))) = Ptrofs.repr (ho + 32 * j)).
  { intros j Hj. unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_intu, Ptrofs.of_int.
    rewrite Int.unsigned_repr by lia.
    rewrite (Ptrofs.unsigned_repr 32) by lia. rewrite (Ptrofs.unsigned_repr j) by lia.
    rewrite (Ptrofs.unsigned_repr ho) by lia. rewrite (Ptrofs.unsigned_repr (32 * j)) by lia. reflexivity. }
  assert (Esub : Int.sub (Int.repr n) (Int.repr 1) = Int.repr (n - 1)) by (unfold Int.sub; rewrite !Int.unsigned_repr by lia; reflexivity).
  pose proof (minv_seps _ _ _ _ Hm) as Hs.
  pose proof (seps_nth _ _ i _ Hs Hi) as Hreg.
  destruct (minv_storebytes_raw _ _ _ _ i Writable hb ho (cmv (P' ++ T) ++ ht) (ho + 32 * n) (cmv T) Hm Hi (perm_refl _))
    as [m' [Hst Hm']]; [lia | rewrite HT, length_app, cmv_app, length_app, HP, HT; lia | rewrite HT; exact Hw |].
  eapply r_assign_copy with (b := hb) (ofs := Ptrofs.repr (ho + 32 * n)) (b' := hb) (ofs' := Ptrofs.repr (ho + 32 * (n - 1))) (bytes := cmv T).
  - eapply eval_Ederef. eapply eval_Ebinop; [apply eval_Etempvar; apply HL; exact Eh | apply eval_Etempvar; apply HL; exact Ec |].
    cbn [sem_binary_operation typeof]. unfold sem_add; cbn. rewrite Ea by lia. reflexivity.
  - eapply eval_Elvalue; [| apply deref_loc_copy; reflexivity].
    eapply eval_Ederef. eapply eval_Ebinop; [apply eval_Etempvar; apply HL; exact Eh | |].
    + eapply eval_Ebinop; [apply eval_Etempvar; apply HL; exact Ec | apply eval_Econst_int | cbn; reflexivity].
    + cbn [sem_binary_operation typeof]. unfold sem_add; cbn. rewrite Esub, Ea by lia. reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite Ptrofs.unsigned_repr by lia. change (alignof_blockcopy ge _) with 8. apply Z.divide_add_r; [exact Ah | exists (4 * (n - 1)); lia].
  - rewrite Ptrofs.unsigned_repr by lia. change (alignof_blockcopy ge _) with 8. apply Z.divide_add_r; [exact Ah | exists (4 * n); lia].
  - right; right; left. rewrite !Ptrofs.unsigned_repr by lia. change (sizeof ge _) with 32. lia.
  - rewrite Ptrofs.unsigned_repr by lia. destruct Hreg as (_ & _ & Hr).
    replace (sizeof ge (typeof (Ederef (Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) (Etempvar _hdr_count tuint) (tptr (Tstruct _http_hdr noattr))) (Tstruct _http_hdr noattr)))) with 32 by reflexivity.
    rewrite (rgp_loadbytes _ _ _ _ _ _ _ Hr) by (rewrite ?length_app, ?cmv_app, ?length_app, ?HP, ?HT; lia).
    f_equal. rewrite cmv_app, <- app_assoc.
    replace (Z.to_nat (ho + 32 * (n - 1) - ho)) with (length (cmv P')) by lia.
    rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O, app_nil_l.
    rewrite firstn_app, HT. replace (Z.to_nat 32 - 32)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
    replace (Z.to_nat 32) with (length (cmv T)) by (rewrite HT; reflexivity). rewrite firstn_all. reflexivity.
  - rewrite Ptrofs.unsigned_repr by lia. exact Hst.
  - apply Hk. replace (cmv (P' ++ T ++ T) ++ skipn 32 ht) with (splice (cmv (P' ++ T) ++ ht) (Z.to_nat (ho + 32 * n - ho)) (cmv T)); [exact Hm'|].
    unfold splice. rewrite HT.
    replace (Z.to_nat (ho + 32 * n - ho)) with (length (cmv (P' ++ T))) by (rewrite cmv_app, length_app, HP, HT; lia).
    rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
    rewrite skipn_app, skipn_all2 by lia. rewrite app_nil_l.
    replace (length (cmv (P' ++ T)) + 32 - length (cmv (P' ++ T)))%nat with 32%nat by lia.
    rewrite !cmv_app, <- !app_assoc. reflexivity.
Qed.
