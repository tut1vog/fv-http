(** * Clight proofs of the URI helpers [http_msg_last_lf] calls *)
From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach MachH RqBase HdBase HdCBase HdC HdC2 Find UriM.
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

(** A read-only call taking one [struct ist] that lives in a local. *)
Ltac call_acc f spec :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ _ [?arg]) _ ?en ?le ?mm) _ =>
  let vid := arg_var arg in
  let b := eval cbv in (match en ! vid with Some (b, _) => b | None => xH end) in
  let i := find_mb R b O in
  lazymatch i with (?n, _) =>
  call_ro f ltac:(idtac; eapply spec;
    [ exact I | exact (seps_nth _ _ n _ (minv_seps _ _ _ _ Hm) eq_refl) | exists 0; reflexivity | .. ];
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

Ltac env_blk en id := eval cbv in (match en ! id with Some (b, _) => b | None => xH end).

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
