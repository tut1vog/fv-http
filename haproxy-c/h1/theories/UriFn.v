(** * Clight proofs of the URI helpers [http_msg_last_lf] calls *)
From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach MachH Lbl RqBase HdBase HdCBase HdC HdC2 Find UriM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Ltac ctype_fin Hk :=
  intros _; eexists;
  (split; [rewrite (call_cont_is _ Hk); reflexivity | apply Mem.unchanged_on_refl]).

Lemma isdigit_spec k m c :
  is_call_cont k -> 0 <= c <= 255 ->
  reaches (Callstate (Internal f_isdigit) [Vint (Int.repr c)] k m)
    (fun S => exists m', S = Returnstate (Vint (if isdigit_z c then Int.one else Int.zero)) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk Hc. fn_enter Hk. repeat step. split_if; repeat step.
  all: intros _; exists m;
    (split; [rewrite (call_cont_is _ Hk) | apply Mem.unchanged_on_refl]);
    unfold isdigit_z; repeat match goal with |- context [?a <=? ?b] => destruct (Z.leb_spec a b) | |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
    simpl; try reflexivity; lia.
Qed.

Ltac call_ctype f spec :=
  call_ro f ltac:(idtac; eapply spec; [exact I | zrng]).

Lemma isalpha_spec k m c :
  is_call_cont k -> 0 <= c <= 255 ->
  reaches (Callstate (Internal f_isalpha) [Vint (Int.repr c)] k m)
    (fun S => exists m', S = Returnstate (Vint (if isalpha_z c then Int.one else Int.zero)) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk Hc. fn_enter Hk. repeat step.
  call_ctype f_islower islower_spec.
  destruct (islower_z c) eqn:E1; repeat step.
  - replace (isalpha_z c) with true by (unfold isalpha_z; unfold islower_z in E1; rewrite E1; reflexivity). fin_ro Hk.
  - call_ctype f_isupper isupper_spec. destruct (isupper_z c) eqn:E2; repeat step;
      [replace (isalpha_z c) with true | replace (isalpha_z c) with false];
      try (unfold isalpha_z; unfold islower_z in E1; unfold isupper_z in E2; rewrite E1, E2; reflexivity); fin_ro Hk.
Qed.

Lemma isalnum_spec k m c :
  is_call_cont k -> 0 <= c <= 255 ->
  reaches (Callstate (Internal f_isalnum) [Vint (Int.repr c)] k m)
    (fun S => exists m', S = Returnstate (Vint (if isalnum_z c then Int.one else Int.zero)) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk Hc. fn_enter Hk. repeat step.
  call_ctype f_isalpha isalpha_spec.
  destruct (isalpha_z c) eqn:E1; repeat step.
  - replace (isalnum_z c) with true by (unfold isalnum_z; rewrite E1; reflexivity). fin_ro Hk.
  - call_ctype f_isdigit isdigit_spec. destruct (isdigit_z c) eqn:E2; repeat step;
      [replace (isalnum_z c) with true | replace (isalnum_z c) with false];
      try (unfold isalnum_z; rewrite E1, E2; reflexivity); fin_ro Hk.
Qed.

Ltac fin_res Hk :=
  finish_ret Hk;
  match goal with Hs : _ |= seps _ |- _ =>
    split; [apply seps1; exact (seps_nth _ _ 0 _ Hs eq_refl)
           | eapply Mem.unchanged_on_implies; [eassumption|]; simpl; tauto] end.

Lemma istnext_spec k m p bres ores cs pi bi oi sb so n :
  is_call_cont k -> perm_order p Writable -> length (cmv cs) = 16%nat -> (8 | ores) -> (8 | oi) ->
  0 <= so -> 0 < n -> so + n < Ptrofs.modulus ->
  m |= seps [mb p bres ores (cmv cs); mb pi bi oi (cmv (istc sb so n))] ->
  reaches (Callstate (Internal f_istnext) [Vptr bres (Ptrofs.repr ores); Vptr bi (Ptrofs.repr oi)] k m)
    (fun S => exists v m', S = Returnstate v k m' /\
       m' |= seps [mb p bres ores (cmv (istc sb (so + 1) (n - 1)))] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p bres ores (cmv cs)]) b o) m m').
Proof.
  intros Hk Hp Hl Ha Hai R1 R2 R3 H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb p bres ores (cmv cs)]) b o)
                 [mb p bres ores (cmv cs); mb pi bi oi (cmv (istc sb so n))] m) by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & _) & _). unfold istc in *.
  setup_callee.
  repeat step. split_ifd. repeat step. fin_res Hk.
Qed.

Lemma isttrim0_spec k m p bres ores cs pi bi oi sb so n :
  is_call_cont k -> perm_order p Writable -> length (cmv cs) = 16%nat -> (8 | ores) -> (8 | oi) ->
  0 <= so -> 0 <= n -> so + n < Ptrofs.modulus ->
  m |= seps [mb p bres ores (cmv cs); mb pi bi oi (cmv (istc sb so n))] ->
  reaches (Callstate (Internal f_isttrim) [Vptr bres (Ptrofs.repr ores); Vptr bi (Ptrofs.repr oi); Vlong (Int64.repr 0)] k m)
    (fun S => exists v m', S = Returnstate v k m' /\
       m' |= seps [mb p bres ores (cmv (istc sb so 0))] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p bres ores (cmv cs)]) b o) m m').
Proof.
  intros Hk Hp Hl Ha Hai R1 R2 R3 H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb p bres ores (cmv cs)]) b o)
                 [mb p bres ores (cmv cs); mb pi bi oi (cmv (istc sb so n))] m) by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & _) & _). unfold istc in *.
  setup_callee.
  repeat step. split_ifd; repeat step.
  2: replace n with 0 by lia.
  all: fin_res Hk.
Qed.

(** [solve_disj], searching every region fact (not just the first). *)
Ltac solve_disj ::=
  simpl_ge;
  first
    [ left;
      lazymatch goal with
      | |- ?b' <> ?b =>
          match goal with
          | HX : m_pred (mb _ b' _ _) ?m0, Hf : ~ Mem.valid_block ?m0 b |- _ =>
              eapply (fresh_ne _ _ _ _ _ _ HX); [first [simpl; lia | vm_compute; lia] | exact Hf]
          end
      end
    | right; left; lia
    | right; right; left; lia
    | right; right; right; lia
    | left;
      lazymatch goal with
      | |- ?b' <> ?b =>
          match goal with
          | HX : m_pred (mb _ b _ _) ?m0, Hf : ~ Mem.valid_block ?m0 b' |- _ =>
              apply not_eq_sym; eapply (fresh_ne _ _ _ _ _ _ HX);
              [first [match goal with E : length _ = _ |- _ => rewrite E; lia end | simpl; lia | apply Nat.ltb_lt; vm_compute; reflexivity] | exact Hf]
          end
      end ].

Ltac wr_fin Ho :=
  split; [reflexivity|];
  rewrite ?cmv_length in Ho |- *; cbv [fold_right fst size_chunk_nat size_chunk Mptr Archi.ptr64] in Ho |- *;
  simpl in Ho |- *; lia.

Ltac solve_wr ::=
  first [ left; assumption
        | right; simpl_ge; intros; simpl; left; split; [reflexivity|]; simpl_ge; lia
        | right; intros; simpl; left; split; [reflexivity|]; simpl_ge; simpl in *; lia
        | right; intros; simpl; right; left; split; [reflexivity|]; simpl_ge; simpl in *; lia
        | right; intros; simpl in *; lia | right; intros; simpl in *; tauto
        | right; let o := fresh "o" in let Ho := fresh "Ho" in intros o Ho; simpl in Ho;
          lazymatch goal with H : forall o, _ <= o < _ -> ?f ?b o |- ?f ?b _ => apply H; lia end
        | right; let o := fresh "o" in let Ho := fresh "Ho" in intros o Ho; simpl;
          first [left; wr_fin Ho | right; left; wr_fin Ho | right; right; left; wr_fin Ho] ].

(** [!p] on a pointer into a region. *)
Ltac unopt ::= vnorm_hook; csimpl;
  first [ reflexivity
        | lazymatch goal with |- context [Mem.weak_valid_pointer ?m ?b ?o] =>
            let W := fresh "W" in assert (W : Mem.weak_valid_pointer m b o = true) by
              (let F := fresh "HF" in mb_fact m b F; eapply (mb_weak_valid m _ b _ _ _ F);
               [ solve_perm
               | rewrite ?cmv_length; cbv [fold_right fst size_chunk_nat size_chunk Mptr Archi.ptr64];
                 rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia); simpl; lia
               | rewrite ?cmv_length; cbv [fold_right fst size_chunk_nat size_chunk Mptr Archi.ptr64]; simpl; lia ]);
            rewrite W; clear W; reflexivity end ].

Ltac show_hyps := repeat match goal with H : ?t |- _ => lazymatch t with minv _ _ _ _ => idtac H ": minv" | _ => idtac H ":" t end; revert H end.

Lemma bsig_eq c n : 0 <= n < 128 -> (Byte.signed c =? n) = (Byte.unsigned c =? n).
Proof.
  intros Hn. unfold Byte.signed. pose proof (Byte.unsigned_range c).
  change Byte.half_modulus with 128 in *. change Byte.modulus with 256 in *.
  destruct (zlt (Byte.unsigned c) 128); [reflexivity|].
  destruct (Z.eqb_spec (Byte.unsigned c - 256) n), (Z.eqb_spec (Byte.unsigned c) n); auto; lia.
Qed.

Ltac arg_var a :=
  lazymatch a with
  | Evar ?v _ => v
  | Efield ?a' _ _ => arg_var a'
  end.

Ltac env_blk en id := eval cbv in (match en ! id with Some (b, _) => b | None => xH end).

(** The block an lvalue argument lives in: a local, or behind a pointer temp. *)
Ltac arg_blk en L a :=
  lazymatch a with
  | Evar ?v _ => env_blk en v
  | Efield ?a' _ _ => arg_blk en L a'
  | Ederef (Etempvar ?t _) _ => lazymatch L with context [(t, Vptr ?b _)] => b end
  end.

(** A read-only call taking one [struct ist] that lives in a local. *)
Ltac call_acc f spec :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ _ [?arg]) _ ?en ?le ?mm) _ =>
  let b := arg_blk en L arg in
  let i := find_mb R b O in
  lazymatch i with (?n, _) =>
  call_ro f ltac:(idtac; eapply spec;
    [ exact I | exact (seps_nth _ _ n _ (minv_seps _ _ _ _ Hm) eq_refl) | first [exists 0; reflexivity | assumption] | .. ];
    try exact I; try lia)
  end end.

(** A struct-returning call [f(&res, arg, ...)] whose result and
    argument are both locals of the caller. *)
Ltac call_res2 f spec :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _ _) (Eaddrof (Evar ?rid _) _ :: ?arg :: _)) _ ?en ?le ?mm) _ =>
  let br := eval cbv in (match en ! rid with Some (b, _) => b | None => xH end) in
  let aid := arg_var arg in
  let ba := eval cbv in (match en ! aid with Some (b, _) => b | None => xH end) in
  lazymatch R with context [mb ?pr br 0 (cmv ?cr)] =>
  lazymatch R with context [mb ?pa ba 0 (cmv ?ca)] =>
  lazymatch ca with [(Mptr, Vptr ?sb (Ptrofs.repr ?so)); (Mint64, Vlong (Int64.repr ?n))] =>
  let Hc := fresh "Hc" in assert (Hc : length (cmv cr) = 16%nat) by reflexivity;
  let kk := cgoal tt in
  eapply r_call_spec with (fd := Internal f);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form2; eapply (spec kk mm pr br 0 cr pa ba 0 sb so n);
    [ exact I | solve_perm | exact Hc | exists 0; reflexivity | exists 0; reflexivity | lia | lia | lia
    | change (istc sb so n) with ca; pre_seps Hm ]
  | let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
    let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [Hs Hu] le' HL'; cbn [opt_upd] in HL'; clear HL;
    lazymatch type of Hs with context [istc ?b1 ?o1 ?n1] =>
      change (istc b1 o1 n1) with ([(Mptr, Vptr b1 (Ptrofs.repr o1)); (Mint64, Vlong (Int64.repr n1))] : list cell) in Hs end;
    post_w Hm Hs Hu ]
  end end end end.

Ltac to_break := repeat (lazymatch goal with |- reaches (State _ Sbreak (Kloop1 _ _ _) _ _ _) _ => fail | _ => step end); step.

Definition null_ist : list cell := [(Mptr, Vlong (Int64.repr 0)); (Mint64, Vlong (Int64.repr 0))].
Definition isto (bs : block) (bo : Z) (o : option (Z * Z)) : list cell :=
  match o with Some (a, l) => istc bs (bo + a) l | None => null_ist end.

Lemma get_host_port_spec k m p bres ores cs ph bh oh q bs bo X a l :
  is_call_cont k -> perm_order p Writable -> length (cmv cs) = 16%nat -> (8 | ores) -> (8 | oh) ->
  0 <= bo -> bo + Z.of_nat (length X) < Ptrofs.modulus -> (0 < length X)%nat -> vok X a l ->
  m |= seps [mb p bres ores (cmv cs); mb ph bh oh (cmv (istc bs (bo + a) l)); mb q bs bo (map Byte X)] ->
  reaches (Callstate (Internal f_http_get_host_port) [Vptr bres (Ptrofs.repr ores); Vptr bh (Ptrofs.repr oh)] k m)
    (fun S => exists v m', S = Returnstate v k m' /\
       m' |= seps [mb p bres ores (cmv (isto bs bo (port_m X a l)))] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p bres ores (cmv cs)]) b o) m m').
Proof.
  intros Hk Hp Hl Ha Hah R1 R2 R0 (V1 & V2 & V3) H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb p bres ores (cmv cs)]) b o)
                 [mb p bres ores (cmv cs); mb ph bh oh (cmv (istc bs (bo + a) l)); mb q bs bo (map Byte X)] m)
    by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & (HX2 & _) & _) & _). unfold istc in *.
  setup_callee.
  repeat step.
  call_acc f_istptr istptr_spec.
  repeat step.
  call_acc f_istend istend_spec.
  repeat step.
  split_ifd.
  { repeat step. call_ist2_local. repeat step.
    replace (port_m X a l) with (@None (Z * Z)) by (unfold port_m; rewrite (proj2 (Z.eqb_eq l 0)) by lia; reflexivity).
    fin_res Hk. }
  run_to_loop.
  lazymatch goal with
  | Hm : minv ?m0 ?fp ?R ?mm, HL : temps ?le _ |- reaches (State ?f (Sloop ?body Sskip) ?kk ?ee ?le ?mm) ?Q =>
      assert (AFTER : forall r le' m', a <= r < a + l -> r = nd_back X (Z.to_nat l) a (a + l) ->
        temps le' [(_ptr, Vptr bs (Ptrofs.repr (bo + r))); (_start, Vptr bs (Ptrofs.repr (bo + a)));
                   (_end, Vptr bs (Ptrofs.repr (bo + (a + l)))); (__res, Vptr bres (Ptrofs.repr ores))] ->
        minv m0 fp R m' -> reaches (State f Sskip kk ee le' m') Q);
      [| assert (LOOP : forall d i le' m', d = Z.to_nat (i - a) -> a <= i <= a + l ->
        temps le' [(_ptr, Vptr bs (Ptrofs.repr (bo + i))); (_start, Vptr bs (Ptrofs.repr (bo + a)));
                   (_end, Vptr bs (Ptrofs.repr (bo + (a + l)))); (__res, Vptr bres (Ptrofs.repr ores))] ->
        minv m0 fp R m' -> nd_back X (Z.to_nat l) a (a + l) = nd_back X d a i ->
        reaches (State f (Sloop body Sskip) kk ee le' m') Q) ]
  end.
  3: { eapply (LOOP _ (a + l)); [reflexivity | lia | solve_temps HL0 | exact Hm0 | f_equal; lia]. }
  - clear dependent le0. clear Hm0. intros r lA mA Hr Er HLA HmA.
    assert (Ep : port_m X a l = if negb (ub X r =? 58) then None else if r + 1 =? a + l then Some (a, 0) else Some (r + 1, a + l - r - 1)).
    { unfold port_m. rewrite (proj2 (Z.eqb_neq l 0)) by lia. rewrite <- Er. reflexivity. }
    rewrite Ep. clear Ep Er.
    repeat step. unfold ub, bu. rewrite bsig_eq by lia.
    split_if; cbn [negb]; [| repeat step; call_ist2_local; repeat step; fin_res Hk].
    repeat step.
    replace (bo + (r + 1) =? bo + (a + l)) with (r + 1 =? a + l) by (destruct (Z.eqb_spec (r + 1) (a + l)), (Z.eqb_spec (bo + (r + 1)) (bo + (a + l))); auto; lia).
    split_if.
    { repeat step. call_res2 f_isttrim isttrim0_spec. repeat step. fin_res Hk. }
    repeat step. call_ist2_local. repeat step. call_res2 f_istnext istnext_spec. repeat step.
    replace (bo + r + 1) with (bo + (r + 1)) by lia.
    fin_res Hk.
  - clear dependent le0. clear Hm0.
    intros d. induction d as [|d IH]; intros i lA mA Ed Hi HLA HmA Hnd.
    + pose proof (f_equal Z.of_nat Ed) as Ed'. rewrite Z2Nat.id in Ed' by lia. cbn in Ed'.
      repeat step. split_ifd. to_break.
      apply (AFTER i); [lia | rewrite Hnd; reflexivity | stemps | exact HmA].
    + pose proof (f_equal Z.of_nat Ed) as Ed'. rewrite Z2Nat.id in Ed' by lia.
      repeat step. split_ifd. repeat step.
      replace (bo + i - 1) with (bo + (i - 1)) in * by lia.
      repeat step. call_ctype f_isdigit isdigit_spec.
      cbn [nd_back] in Hnd. rewrite (proj2 (Z.ltb_lt a i)) in Hnd by lia. unfold ub, bu in Hnd.
      destruct (isdigit_z (Byte.unsigned (nth (Z.to_nat (i - 1)) X Byte.zero))).
      * repeat (lazymatch goal with |- reaches (State _ (Sloop _ _) _ _ _ _) _ => fail | _ => step end).
        eapply (IH (i - 1)); [lia | lia | stemps | eassumption | exact Hnd].
      * to_break. apply (AFTER (i - 1)); [lia | rewrite Hnd; reflexivity | stemps | eassumption].
Qed.

(** ** [http_is_default_port] *)

Lemma beqb_eq s t : UriM.beqb s t = Callee.beqb s t.
Proof.
  unfold Callee.beqb. destruct (list_eq_dec Byte.eq_dec s t) as [<-|N].
  - induction s as [|a s IH]; cbn [UriM.beqb]; [reflexivity|]. rewrite Z.eqb_refl, IH. reflexivity.
  - revert t N. induction s as [|a s IH]; intros [|b t] N; cbn [UriM.beqb]; auto; [congruence|].
    destruct (Z.eqb_spec (bu a) (bu b)) as [E|E]; cbn [andb]; auto.
    assert (a = b) by (unfold bu in E; rewrite <- (Byte.repr_unsigned a), <- (Byte.repr_unsigned b), E; reflexivity). subst.
    apply IH. congruence.
Qed.

Lemma usub_sub X a l : usub X a l = MachC.sub X a l.
Proof. reflexivity. Qed.

Lemma isteq_call k m b1 o1 b2 o2 sb1 so1 sb2 so2 (s t : list byte) n1 n2 p1 p2 q1 q2 :
  is_call_cont k -> n1 = Z.of_nat (length s) -> n2 = Z.of_nat (length t) ->
  m |= mb p1 b1 o1 (cmv [(Mptr, Vptr sb1 (Ptrofs.repr so1)); (Mint64, Vlong (Int64.repr n1))]) -> (8 | o1) ->
  m |= mb p2 b2 o2 (cmv [(Mptr, Vptr sb2 (Ptrofs.repr so2)); (Mint64, Vlong (Int64.repr n2))]) -> (8 | o2) ->
  m |= mb q1 sb1 so1 (map Byte s) -> m |= mb q2 sb2 so2 (map Byte t) ->
  reaches (Callstate (Internal f_isteq) [Vptr b1 (Ptrofs.repr o1); Vptr b2 (Ptrofs.repr o2)] k m)
    (fun S => exists m', S = Returnstate (Vint (Int.repr (if Callee.beqb s t then 1 else 0))) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof. intros Hk -> -> H1 A1 H2 A2 H3 H4. eapply isteq_spec; eassumption. Qed.


(** [isteq]/[isteqi] on two locals of the callee. *)
Ltac call_isteq_env :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar ?fid _) [?a1; ?a2]) _ ?en ?le ?mm) _ =>
  let i1 := arg_var a1 in let i2 := arg_var a2 in
  let b1 := env_blk en i1 in let b2 := env_blk en i2 in
  let r1 := find_mb R b1 O in
  lazymatch r1 with (?n1, mb _ _ _ (cmv [(Mptr, Vptr ?sb1 (Ptrofs.repr ?so1)); (Mint64, Vlong (Int64.repr ?l1))])) =>
  let s := ist_bytes R sb1 so1 l1 in
  let r2 := find_mb R b2 O in
  lazymatch r2 with (?n2, mb _ _ _ (cmv [(Mptr, Vptr ?sb2 (Ptrofs.repr ?so2)); (Mint64, Vlong (Int64.repr ?l2))])) =>
  let t := ist_bytes R sb2 so2 l2 in
  lazymatch fid with
  | _isteqi =>
    let rl := find_mb R constr:(b_ist_lc) O in
    lazymatch rl with (?nl, _) =>
    eapply r_call_spec with (fd := Internal f_isteqi);
    [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
    [ apply call_form; eapply (isteqi_call _ _ _ _ _ _ sb1 so1 sb2 so2 s t l1 l2);
      [ exact I | first [reflexivity | symmetry; apply sub_len; lia] | first [reflexivity | symmetry; apply sub_len; lia]
      | mb_of_idx Hm n1 | exists 0; reflexivity | mb_of_idx Hm n2 | exists 0; reflexivity
      | ist_fact Hm R | ist_fact Hm R | mb_of_idx Hm nl ]
    | let v := fresh "v" in let m' := fresh "m" in let Hu := fresh "Hu" in let le' := fresh "le" in let HL' := fresh "HL" in
      intros v m' [-> Hu] le' HL'; cbn [opt_upd] in HL'; norm_temps HL';
      let Hm' := fresh "Hm" in pose proof (minv_ro _ _ _ _ _ Hm Hu) as Hm'; clear Hm Hu HL;
      let E := fresh "Eq" in destruct (ieqb s t) eqn:E ]
    end
  | _isteq =>
    eapply r_call_spec with (fd := Internal f_isteq);
    [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
    [ apply call_form; eapply (isteq_call _ _ _ _ _ _ sb1 so1 sb2 so2 s t l1 l2);
      [ exact I | first [reflexivity | symmetry; apply sub_len; lia] | first [reflexivity | symmetry; apply sub_len; lia]
      | mb_of_idx Hm n1 | exists 0; reflexivity | mb_of_idx Hm n2 | exists 0; reflexivity
      | ist_fact Hm R | ist_fact Hm R ]
    | let v := fresh "v" in let m' := fresh "m" in let Hu := fresh "Hu" in let le' := fresh "le" in let HL' := fresh "HL" in
      intros v m' [-> Hu] le' HL'; cbn [opt_upd] in HL'; norm_temps HL';
      let Hm' := fresh "Hm" in pose proof (minv_ro _ _ _ _ _ Hm Hu) as Hm'; clear Hm Hu HL;
      let E := fresh "Eq" in destruct (Callee.beqb s t) eqn:E ]
  end end end end.

Ltac dp_fin Hk :=
  unfold s2bytes in *; unfold s_443, s_80, s_http, s_https, lit; repeat rewrite beqb_eq; unfold usub, MachC.sub in *;
  repeat match goal with E : ?c = true |- context [?c] => rewrite E | E : ?c = false |- context [?c] => rewrite E end;
  cbn [orb andb]; fin_ro Hk.

Lemma is_default_port_spec k m ps bsc osc pp bp op q bs bo X pa pl (sch : option (Z * Z)) :
  is_call_cont k -> (8 | osc) -> (8 | op) -> 0 <= bo -> bo + Z.of_nat (length X) < Ptrofs.modulus ->
  (0 < length X)%nat -> vok X pa pl ->
  (match sch with Some (sa, sn) => vok X sa sn | None => True end) ->
  m |= seps ([mb ps bsc osc (cmv (isto bs bo sch)); mb pp bp op (cmv (istc bs (bo + pa) pl)); mb q bs bo (map Byte X)] ++ g2_regions) ->
  reaches (Callstate (Internal f_http_is_default_port) [Vptr bsc (Ptrofs.repr osc); Vptr bp (Ptrofs.repr op)] k m)
    (fun S => exists m', S = Returnstate (Vint (if defport_m X (sch_bytes X sch) pa pl then Int.one else Int.zero)) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof.
  intros Hk A1 A2 R1 R2 R0 (V1 & V2 & V3) Vs H.
  assert (Hm : minv m (fun _ _ => False)
                 ([mb ps bsc osc (cmv (isto bs bo sch)); mb pp bp op (cmv (istc bs (bo + pa) pl)); mb q bs bo (map Byte X)] ++ g2_regions) m)
    by (apply minv_init; exact H).
  unfold g2_regions in Hm; cbn [app map lits2] in Hm. unfold istc in Hm.
  pose proof H as (HX0 & (HX1 & (HX2 & _) & _) & _).
  destruct sch as [[sa sn]|]; cbn [isto sch_bytes] in Hm, HX0 |- *; [unfold istc in Hm, HX0, HX1|unfold null_ist in Hm, HX0; unfold istc in HX1].
  1: destruct Vs as (S1 & S2 & S3).
  all: setup_callee.
  all: repeat step.
  all: call_acc f_istlen istlen_spec.
  all: unfold defport_m.
  all: repeat step.
  all: destruct (Z.eqb_spec pl 0); repeat step; [fin_ro Hk|].
  - call_acc f_isttest isttest_ptr_spec;
      [ lazymatch goal with |- ?mm |= mb _ bs _ _ => let F := fresh in mb_fact mm bs F; exact F end
      | rewrite length_map; lia | rewrite length_map; lia | ].
    repeat (first [call_ist2_local | call_isteq_env | step]).
    all: dp_fin Hk.
  - call_acc f_isttest isttest_null_spec.
    repeat (first [call_ist2_local | call_isteq_env | step]).
    all: dp_fin Hk.
Qed.

Lemma mb_cells2 m p b o c1 c2 rest : m |= mb p b o (cmv (c1 :: c2 :: rest)) -> m |= mb p b o (cmv [c1; c2]).
Proof. intros H. apply (mb_prefix _ _ _ _ _ (cmv rest)). rewrite <- cmv_app. exact H. Qed.

(** As [call_acc], the [struct ist] being the first field of a larger region. *)
Ltac call_acc2 f spec :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ _ [?arg]) _ ?en ?le ?mm) _ =>
  let b := arg_blk en L arg in
  let i := find_mb R b O in
  lazymatch i with (?n, _) =>
  call_ro f ltac:(idtac; eapply spec;
    [ exact I | eapply mb_cells2; exact (seps_nth _ _ n _ (minv_seps _ _ _ _ Hm) eq_refl) | first [exists 0; reflexivity | assumption] | .. ];
    try exact I; try lia)
  end end.

Lemma sw_byte c k : 0 <= k < 128 -> (Int.unsigned (Int.repr (Byte.signed c)) = k <-> Byte.unsigned c = k).
Proof.
  intros Hk. unfold Byte.signed. pose proof (Byte.unsigned_range c).
  change Byte.half_modulus with 128 in *. change Byte.modulus with 256 in *.
  destruct (zlt (Byte.unsigned c) 128).
  - rewrite Int.unsigned_repr by (unfold Int.max_unsigned; simpl; lia). tauto.
  - rewrite Int.unsigned_repr_eq. change Int.modulus with 4294967296.
    rewrite Z.mod_eq by lia.
    replace ((Byte.unsigned c - 256) / 4294967296) with (-1).
    + split; intros; lia.
    + apply Z.div_unique with (Byte.unsigned c - 256 + 4294967296); lia.
Qed.

Ltac sw_case :=
  unfold select_switch; cbn [select_switch_case select_switch_default seq_of_labeled_statement];
  repeat match goal with |- context [zeq ?k ?v] =>
    let E := fresh "Esw" in
    destruct (zeq k v) as [E|E];
    [ symmetry in E; apply sw_byte in E; [|lia] | apply not_eq_sym in E; rewrite sw_byte in E; [|lia] ] end;
  cbn [select_switch_case select_switch_default seq_of_labeled_statement].

(** ** [http_uri_parser_init] *)

Definition fmt_m (X : list byte) (u n : Z) : Z :=
  if n =? 0 then 0 else if ub X u =? 42 then 1 else if ub X u =? 47 then 2 else 3.

(** [struct http_uri_parser]: [uri], [state], [format]. *)
Definition parser_c (bs : block) (o n st fmt : Z) : list cell :=
  [(Mptr, Vptr bs (Ptrofs.repr o)); (Mint64, Vlong (Int64.repr n)); (Mint32, Vint (Int.repr st)); (Mint32, Vint (Int.repr fmt))].

Lemma uri_parser_init_spec k m p bres ores cs pu bu' ou q bs bo X u n :
  is_call_cont k -> perm_order p Writable -> length (cmv cs) = 24%nat -> (8 | ores) -> (8 | ou) ->
  0 <= bo -> bo + Z.of_nat (length X) < Ptrofs.modulus -> (0 < length X)%nat -> vok X u n -> u < Z.of_nat (length X) ->
  m |= seps [mb p bres ores (cmv cs); mb pu bu' ou (cmv (istc bs (bo + u) n)); mb q bs bo (map Byte X)] ->
  reaches (Callstate (Internal f_http_uri_parser_init) [Vptr bres (Ptrofs.repr ores); Vptr bu' (Ptrofs.repr ou)] k m)
    (fun S => exists v m', S = Returnstate v k m' /\
       m' |= seps [mb p bres ores (cmv (parser_c bs (bo + u) n 0 (fmt_m X u n)))] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p bres ores (cmv cs)]) b o) m m').
Proof.
  intros Hk Hp Hl Ha Hau R1 R2 R0 (V1 & V2 & V3) V4 H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb p bres ores (cmv cs)]) b o)
                 [mb p bres ores (cmv cs); mb pu bu' ou (cmv (istc bs (bo + u) n)); mb q bs bo (map Byte X)] m)
    by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & (HX2 & _) & _) & _). unfold istc in *.
  setup_callee.
  repeat step.
  call_acc2 f_istlen istlen_spec.
  repeat step.
  unfold fmt_m. split_if.
  { repeat step. unfold parser_c. fin_res Hk. }
  repeat step. call_acc2 f_istptr istptr_spec. repeat step.
  eapply r_switch; [ev | reflexivity | ].
  sw_case.
  all: repeat step.
  all: unfold ub, bu, parser_c; decide_conds; cbn [negb]; fin_res Hk.
Qed.

(** Finish a callee that wrote several of its caller's regions. *)
Ltac pick_regions W R :=
  lazymatch W with
  | [] => constr:(@nil massert)
  | mb _ ?b _ _ :: ?W' => let r := find_mb R b O in let t := pick_regions W' R in
      lazymatch r with (_, ?A) => constr:(A :: t) end
  end.

Ltac fin_resW Hk :=
  let Hm' := fresh "Hm'" in
  intros Hm'; cbn [call_cont]; rewrite ?(call_cont_is _ Hk);
  eexists; eexists; split; [reflexivity|];
  split;
  [ lazymatch goal with |- _ |= seps ?W => lazymatch type of Hm' with minv _ _ ?R _ =>
      let W' := pick_regions W R in let F := rm_all W' R in
      let Hw := fresh "Hw" in
      assert (Hw : _ |= seps W') by (apply (minv_seps_pre _ _ R _ W' F Hm'); cbn [app]; perm_solve);
      exact Hw end end
  | destruct (minv_exit _ _ _ _ Hm') as [_ Hu]; eapply Mem.unchanged_on_implies; [exact Hu|]; simpl; tauto ].

Lemma eqb_add_l a x y : (a + x =? a + y) = (x =? y).
Proof. destruct (Z.eqb_spec (a + x) (a + y)), (Z.eqb_spec x y); auto; lia. Qed.
Lemma ltb_add_l a x y : (a + x <? a + y) = (x <? y).
Proof. destruct (Z.ltb_spec (a + x) (a + y)), (Z.ltb_spec x y); auto; lia. Qed.

Ltac canon := rewrite ?eqb_add_l, ?ltb_add_l; unfold ub, bu; rewrite ?bsig_eq by lia.

(** ** [http_parse_scheme] *)

Ltac goto_local Hk :=
  lazymatch goal with |- reaches (State ?f (Sgoto ?L) ?k _ _ _) _ =>
  let body := eval cbv [f fn_body] in (fn_body f) in
  eapply r_goto;
  [ change (fn_body f) with body; cbn [call_cont]; rewrite (call_cont_is _ Hk); eexists; vm_compute; reflexivity
  | change (fn_body f) with body; cbn [call_cont]; rewrite (call_cont_is _ Hk);
    let s := fresh "s" in let k' := fresh "k" in let E := fresh "E" in intros s k' E;
    lazymatch type of E with find_label _ _ ?kc = _ =>
      let r := fl L body kc in
      let E2 := fresh in assert (E2 : find_label L body kc = r) by (vm_compute; reflexivity);
      rewrite E2 in E; injection E; clear E E2; intros; subst s k' end ]
  end.

Definition sch_after (u n : Z) (sch : option (Z * Z)) : Z * Z :=
  match sch with Some (_, k) => (u + k, n - k) | None => (u, n) end.

Ltac n12 := repeat match goal with H : context [?a + 1 + 1] |- _ => replace (a + 1 + 1) with (a + 2) in H by lia end.

Ltac nf_tac Hk :=
  goto_local Hk; repeat step; call_ist2_local; repeat step;
  n12; unfold ub, bu; decide_conds; cbn [andb sch_after isto]; unfold parser_c, null_ist; fin_resW Hk.

Ltac ps_run Hk :=
  repeat (first [ lazymatch goal with |- reaches (State _ (Sgoto _) _ _ _ _) _ => nf_tac Hk end
                | lazymatch goal with |- reaches (State _ (Scall _ (Evar _ist2 _) _) _ _ _ _) _ => call_ist2_local end
                | step | progress canon | split_ifd ]).

Ltac hyp_dec H :=
  repeat (match type of H with
   | context [?a <? ?b] => first [rewrite (proj2 (Z.ltb_lt a b)) in H by lia | rewrite (proj2 (Z.ltb_ge a b)) in H by lia]
   | context [?a =? ?b] => first [rewrite (proj2 (Z.eqb_eq a b)) in H by lia | rewrite (proj2 (Z.eqb_neq a b)) in H by lia]
   | context [isalnum_z ?x] => match goal with E : isalnum_z x = _ |- _ => rewrite E in H end
   end; cbn [andb orb] in H).

Ltac loop_run :=
  repeat (first [ lazymatch goal with |- reaches (State _ Sbreak (Kloop1 _ _ _) _ _ _) _ => fail | _ => idtac end;
                  lazymatch goal with |- reaches (State _ (Sloop _ _) _ _ _ _) _ => fail | _ => idtac end;
                  first [ step | progress canon | split_ifd
                        | call_ctype f_isalnum isalnum_spec;
                          match goal with H : context [isalnum_z ?c] |- _ => destruct (isalnum_z c) eqn:? end ] ]).

Lemma parse_scheme_spec k m p bres ores cs pp bp op q bs bo X u n :
  is_call_cont k -> perm_order p Writable -> perm_order pp Writable -> length (cmv cs) = 16%nat -> (8 | ores) -> (8 | op) ->
  0 <= bo -> bo + Z.of_nat (length X) < Ptrofs.modulus -> vok X u n -> 0 < n ->
  m |= seps [mb p bres ores (cmv cs); mb pp bp op (cmv (parser_c bs (bo + u) n 0 3)); mb q bs bo (map Byte X)] ->
  reaches (Callstate (Internal f_http_parse_scheme) [Vptr bres (Ptrofs.repr ores); Vptr bp (Ptrofs.repr op)] k m)
    (fun S => exists v m', S = Returnstate v k m' /\
       m' |= seps [mb p bres ores (cmv (isto bs bo (scheme_m X u n)));
                   mb pp bp op (cmv (let '(ua, un) := sch_after u n (scheme_m X u n) in parser_c bs (bo + ua) un 1 3))] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p bres ores (cmv cs); mb pp bp op (cmv (parser_c bs (bo + u) n 0 3))]) b o) m m').
Proof.
  intros Hk Hp Hpp Hl Ha Hap R1 R2 (V1 & V2 & V3) V4 H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb p bres ores (cmv cs); mb pp bp op (cmv (parser_c bs (bo + u) n 0 3))]) b o)
                 [mb p bres ores (cmv cs); mb pp bp op (cmv (parser_c bs (bo + u) n 0 3)); mb q bs bo (map Byte X)] m)
    by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & (HX2 & _) & _) & _). unfold parser_c in *.
  setup_callee.
  repeat step.
  call_acc2 f_istptr istptr_spec. repeat step.
  call_acc2 f_istend istend_spec. repeat step.
  call_ctype f_isalpha isalpha_spec.
  destruct (isalpha_z (Byte.unsigned (nth (Z.to_nat u) X Byte.zero))) eqn:Ea.
  2: { repeat step. replace (scheme_m X u n) with (@None (Z * Z)) by (unfold scheme_m, ub, bu; rewrite Ea; reflexivity).
       cbn [sch_after isto]. goto_local Hk. repeat step. call_ist2_local. repeat step.
       unfold parser_c, null_ist. fin_resW Hk. }
  run_to_loop.
  set (e := u + n) in *.
  set (sp := sch_span X (Z.to_nat n) (u + 1) e).
  assert (Esch : scheme_m X u n = if (sp <? e) && (ub X sp =? 58) && (sp + 1 <? e) && (ub X (sp + 1) =? 47) && (sp + 2 <? e) && (ub X (sp + 2) =? 47)
                                  then Some (u, sp + 3 - u) else None)
    by (unfold scheme_m, ub, bu; rewrite Ea; reflexivity).
  rewrite Esch. clear Esch.
  lazymatch goal with
  | Hm : minv ?m0 ?fp ?R ?mm, HL : temps ?le _ |- reaches (State ?f (Sloop ?body Sskip) ?kk ?ee ?le ?mm) ?Q =>
      assert (AFTER : forall le' m', u + 1 <= sp <= e ->
        temps le' [(_ptr, Vptr bs (Ptrofs.repr (bo + sp))); (_start, Vptr bs (Ptrofs.repr (bo + u)));
                   (_end, Vptr bs (Ptrofs.repr (bo + e))); (_parser, Vptr bp (Ptrofs.repr op)); (__res, Vptr bres (Ptrofs.repr ores))] ->
        minv m0 fp R m' -> reaches (State f Sskip kk ee le' m') Q);
      [| assert (LOOP : forall d i le' m', d = Z.to_nat (e - i) -> u + 1 <= i <= e ->
        temps le' [(_ptr, Vptr bs (Ptrofs.repr (bo + i))); (_start, Vptr bs (Ptrofs.repr (bo + u)));
                   (_end, Vptr bs (Ptrofs.repr (bo + e))); (_parser, Vptr bp (Ptrofs.repr op)); (__res, Vptr bres (Ptrofs.repr ores))] ->
        minv m0 fp R m' -> sp = sch_span X (S d) i e ->
        reaches (State f (Sloop body Sskip) kk ee le' m') Q) ]
  end.
  3: { lazymatch goal with HL : temps _ _, Hm : minv _ _ _ _ |- _ =>
         eapply (LOOP _ (u + 1)); [reflexivity | lia | solve_temps HL | exact Hm | ] end.
       unfold sp. replace (Z.to_nat n) with (S (Z.to_nat (e - (u + 1)))) by lia. reflexivity. }
  - clear dependent le. intros lA mA Hr HLA HmA.
    ps_run Hk.
    n12. unfold ub, bu. decide_conds. cbn [andb sch_after isto].
    replace (u + (sp + 3 - u)) with (sp + 1 + 1 + 1) by lia.
    replace (sp + 3 - u) with (sp + 1 + 1 + 1 - u) by lia.
    replace (n - (sp + 1 + 1 + 1 - u)) with (e - (sp + 1 + 1 + 1)) by (unfold e; lia).
    unfold parser_c, istc. fin_resW Hk.
  - clear dependent le. intros d. induction d as [|d IH]; intros i lA mA Ed Hi HLA HmA Hsp.
    + pose proof (f_equal Z.of_nat Ed) as Ed'. rewrite Z2Nat.id in Ed' by lia. cbn in Ed'.
      cbn [sch_span] in Hsp. unfold ub, bu in Hsp. hyp_dec Hsp.
      step. loop_run. step.
      apply AFTER; [lia | rewrite Hsp; stemps | eassumption].
    + pose proof (f_equal Z.of_nat Ed) as Ed'. rewrite Z2Nat.id in Ed' by lia.
      cbn [sch_span] in Hsp. unfold ub, bu in Hsp.
      step. loop_run.
      all: hyp_dec Hsp.
      all: first
        [ lazymatch goal with |- reaches (State _ (Sloop _ _) _ _ _ _) _ =>
            eapply (IH (i + 1)); [lia | lia | stemps | eassumption | exact Hsp] end
        | step; apply AFTER; [lia | rewrite Hsp; stemps | eassumption] ].
Qed.

(** ** [http_parse_authority(parser, 1)] *)

Lemma parse_authority_spec k m p bres ores cs pp bp op q bs bo X u n :
  is_call_cont k -> perm_order p Writable -> perm_order pp Writable -> length (cmv cs) = 16%nat -> (8 | ores) -> (8 | op) ->
  0 <= bo -> bo + Z.of_nat (length X) < Ptrofs.modulus -> (0 < length X)%nat -> vok X u n ->
  m |= seps [mb p bres ores (cmv cs); mb pp bp op (cmv (parser_c bs (bo + u) n 1 3)); mb q bs bo (map Byte X)] ->
  reaches (Callstate (Internal f_http_parse_authority) [Vptr bres (Ptrofs.repr ores); Vptr bp (Ptrofs.repr op); Vint (Int.repr 1)] k m)
    (fun S => exists v m', S = Returnstate v k m' /\
       m' |= seps [mb p bres ores (cmv (let '(sa, pa) := auth_scan X (Z.to_nat n) u (u + n) u in istc bs (bo + sa) (pa - sa)));
                   mb pp bp op (cmv (let '(sa, pa) := auth_scan X (Z.to_nat n) u (u + n) u in parser_c bs (bo + pa) (u + n - pa) 2 3))] /\
       Mem.unchanged_on (fun b o => ~ m_footprint (seps [mb p bres ores (cmv cs); mb pp bp op (cmv (parser_c bs (bo + u) n 1 3))]) b o) m m').
Proof.
  intros Hk Hp Hpp Hl Ha Hap R1 R2 R0 (V1 & V2 & V3) H.
  assert (Hm : minv m (fun b o => m_footprint (seps [mb p bres ores (cmv cs); mb pp bp op (cmv (parser_c bs (bo + u) n 1 3))]) b o)
                 [mb p bres ores (cmv cs); mb pp bp op (cmv (parser_c bs (bo + u) n 1 3)); mb q bs bo (map Byte X)] m)
    by (apply minv_init; exact H).
  pose proof H as (HX0 & (HX1 & (HX2 & _) & _) & _). unfold parser_c in *.
  set (e := u + n) in *.
  destruct (auth_scan X (Z.to_nat n) u e u) as [sa pa] eqn:Eas.
  setup_callee.
  repeat step.
  call_acc2 f_istptr istptr_spec. repeat step.
  call_acc2 f_istend istend_spec. run_to_loop.
  lazymatch goal with
  | Hm : minv ?m0 ?fp ?R ?mm, HL : temps ?le _ |- reaches (State ?f (Sloop ?body Sskip) ?kk ?ee ?le ?mm) ?Q =>
      assert (AFTER : forall le' m', u <= sa <= pa -> pa <= e ->
        temps le' [(_ptr, Vptr bs (Ptrofs.repr (bo + pa))); (_start, Vptr bs (Ptrofs.repr (bo + sa)));
                   (_end, Vptr bs (Ptrofs.repr (bo + e))); (_parser, Vptr bp (Ptrofs.repr op)); (__res, Vptr bres (Ptrofs.repr ores))] ->
        minv m0 fp R m' -> reaches (State f Sskip kk ee le' m') Q);
      [| assert (LOOP : forall d i st le' m', d = Z.to_nat (e - i) -> u <= st <= i -> i <= e ->
        temps le' [(_ptr, Vptr bs (Ptrofs.repr (bo + i))); (_start, Vptr bs (Ptrofs.repr (bo + st)));
                   (_end, Vptr bs (Ptrofs.repr (bo + e))); (_parser, Vptr bp (Ptrofs.repr op)); (__res, Vptr bres (Ptrofs.repr ores));
                   (_no_userinfo, Vint (Int.repr 1))] ->
        minv m0 fp R m' -> (sa, pa) = auth_scan X d i e st ->
        reaches (State f (Sloop body Sskip) kk ee le' m') Q) ]
  end.
  3: { lazymatch goal with HL : temps _ _, Hm : minv _ _ _ _ |- _ =>
         eapply (LOOP _ u u); [reflexivity | lia | lia | solve_temps HL | exact Hm | ] end.
       replace (e - u) with n by (unfold e; lia). rewrite Eas. reflexivity. }
  - intros lA mA Hs1 Hs2 HLA HmA.
    repeat step. call_ist2_local. repeat step. call_ist2_local. repeat step.
    unfold parser_c, istc. fin_resW Hk.
  - intros d. induction d as [|d IH]; intros i st lA mA Ed Hi Hie HLA HmA Hsp.
    + pose proof (f_equal Z.of_nat Ed) as Ed'. rewrite Z2Nat.id in Ed' by lia. cbn in Ed'.
      cbn [auth_scan] in Hsp. injection Hsp as -> ->.
      step. loop_run. step.
      apply AFTER; [lia | lia | stemps | eassumption].
    + pose proof (f_equal Z.of_nat Ed) as Ed'. rewrite Z2Nat.id in Ed' by lia.
      cbn [auth_scan] in Hsp. unfold ub, bu in Hsp.
      step. loop_run.
      all: hyp_dec Hsp.
      all: first
        [ lazymatch goal with |- reaches (State _ (Sloop _ _) _ _ _ _) _ =>
            first [ eapply (IH (i + 1) (i + 1)); [lia | lia | lia | stemps | eassumption | exact Hsp]
                  | eapply (IH (i + 1) st); [lia | lia | lia | stemps | eassumption | exact Hsp] ] end
        | step; injection Hsp as -> ->; apply AFTER; [lia | lia | stemps | eassumption] ].
Qed.

