(** * [http_msg_complete_header] *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach MachH MachC Lbl RqBase HdBase Sep2 HdCBase DW SetHdr.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Definition trim1_body : statement := (Ssequence (Ssequence (Sifthenelse (Ebinop Olt (Etempvar _sov tuint) (Etempvar _eol tuint) tint) (Ssequence (Sset _t'251 (Ederef (Ebinop Oadd (Etempvar _start (tptr tschar)) (Etempvar _sov tuint) (tptr tschar)) tschar)) (Ssequence (Sset _t'252 (Ederef (Ebinop Oadd (Evar _http_char_classes (tarray tuchar 256)) (Ecast (Etempvar _t'251 tschar) tuchar) (tptr tuchar)) tuchar)) (Sset _t'80 (Ecast (Ebinop Oand (Etempvar _t'252 tuchar) (Econst_int (Int.repr 4) tint) tint) tbool)))) (Sset _t'80 (Econst_int (Int.repr 0) tint))) (Sifthenelse (Etempvar _t'80 tint) Sskip Sbreak)) (Sset _sov (Ebinop Oadd (Etempvar _sov tuint) (Econst_int (Int.repr 1) tint) tuint))).
Definition trim2_body : statement := (Ssequence (Ssequence (Sifthenelse (Ebinop Ogt (Ebinop Osub (Etempvar _eol tuint) (Econst_int (Int.repr 1) tint) tuint) (Etempvar _sov tuint) tint) (Ssequence (Sset _t'249 (Ederef (Ebinop Oadd (Etempvar _start (tptr tschar)) (Ebinop Osub (Etempvar _eol tuint) (Econst_int (Int.repr 1) tint) tuint) (tptr tschar)) tschar)) (Ssequence (Sset _t'250 (Ederef (Ebinop Oadd (Evar _http_char_classes (tarray tuchar 256)) (Ecast (Etempvar _t'249 tschar) tuchar) (tptr tuchar)) tuchar)) (Sset _t'81 (Ecast (Ebinop Oand (Etempvar _t'250 tuchar) (Econst_int (Int.repr 4) tint) tint) tbool)))) (Sset _t'81 (Econst_int (Int.repr 0) tint))) (Sifthenelse (Etempvar _t'81 tint) Sskip Sbreak)) (Sset _eol (Ebinop Osub (Etempvar _eol tuint) (Econst_int (Int.repr 1) tint) tuint))).

Lemma trim1_range sk x f i e : i <= e -> i <= trim1 sk x f i e <= e.
Proof.
  revert i. induction f as [|f IH]; intros i H; cbn [trim1]; [lia|].
  destruct (i <? e) eqn:E; cbn [andb]; [|lia].
  destruct (cls x (sk + i) 4); [|lia]. apply Z.ltb_lt in E. specialize (IH (i + 1)). lia.
Qed.

Lemma trim2_range sk x f e i : i <= e -> i <= trim2 sk x f e i <= e.
Proof.
  revert e. induction f as [|f IH]; intros e H; cbn [trim2]; [lia|].
  destruct (i <? e - 1) eqn:E; cbn [andb]; [|lia].
  destruct (cls x (sk + e - 1) 4); [|lia]. apply Z.ltb_lt in E. specialize (IH (e - 1)). lia.
Qed.

Lemma sub_len (x : list byte) a l : 0 <= a -> 0 <= l -> a + l <= Z.of_nat (length x) -> Z.of_nat (length (sub x a l)) = l.
Proof.
  intros H1 H2 H3. unfold sub. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma mb_prefix m p b o l1 l2 : m |= mb p b o (l1 ++ l2) -> m |= mb p b o l1.
Proof.
  intros H. pose proof (mb_sub m p b o [] l1 l2 H) as H'. cbn [length Z.of_nat] in H'. rewrite Z.add_0_r in H'. exact H'.
Qed.

Lemma isteqi_call k m b1 o1 b2 o2 sb1 so1 sb2 so2 (s t : list byte) n1 n2 p1 p2 q1 q2 pl :
  is_call_cont k -> n1 = Z.of_nat (length s) -> n2 = Z.of_nat (length t) ->
  m |= mb p1 b1 o1 (cmv [(Mptr, Vptr sb1 (Ptrofs.repr so1)); (Mint64, Vlong (Int64.repr n1))]) -> (8 | o1) ->
  m |= mb p2 b2 o2 (cmv [(Mptr, Vptr sb2 (Ptrofs.repr so2)); (Mint64, Vlong (Int64.repr n2))]) -> (8 | o2) ->
  m |= mb q1 sb1 so1 (map Byte s) -> m |= mb q2 sb2 so2 (map Byte t) -> m |= mb pl b_ist_lc 0 lc_mv ->
  reaches (Callstate (Internal f_isteqi) [Vptr b1 (Ptrofs.repr o1); Vptr b2 (Ptrofs.repr o2)] k m)
    (fun S => exists m', S = Returnstate (Vint (Int.repr (if ieqb s t then 1 else 0))) k m' /\
                     Mem.unchanged_on (fun _ _ => True) m m').
Proof. intros Hk -> -> H1 A1 H2 A2 H3 H4 H5. eapply isteqi_spec; eassumption. Qed.

(** The bytes an [ist] region points to: a slice of the buffer, or a literal. *)
Ltac ist_bytes R sb so1 n1 :=
  lazymatch R with
  | mb _ sb ?o (map Byte ?X) :: _ => let a := off_of so1 o in constr:(sub X a n1)
  | mb _ sb 0 (map Byte ?t ++ [Byte Byte.zero]) :: _ => t
  | _ :: ?R' => ist_bytes R' sb so1 n1
  end.

Ltac mb_of_idx Hm n := exact (seps_nth _ _ n _ (minv_seps _ _ _ _ Hm) eq_refl).

Ltac ist_fact Hm R :=
  lazymatch goal with
  | |- _ |= mb _ ?sb ?so1 (map Byte (sub ?X ?a ?l)) =>
      let r := find_mb R sb O in
      lazymatch r with (?n, mb ?p _ ?o _) =>
        apply (mb_slice _ p sb o X a l); [mb_of_idx Hm n | lia | lia | lia] end
  | |- _ |= mb _ ?sb _ (map Byte ?t) =>
      let r := find_mb R sb O in
      lazymatch r with (?n, mb ?p _ _ _) => apply (mb_prefix _ p sb 0 _ [Byte Byte.zero]); mb_of_idx Hm n end
  end.

Ltac call_isteqi :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _isteqi _) [Evar ?i1 _; ?a2]) _ _ ?le ?mm) _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  let r1 := find_mb R constr:(bf i1) O in
  lazymatch r1 with (?n1, mb _ _ _ (cmv [(Mptr, Vptr ?sb1 (Ptrofs.repr ?so1)); (Mint64, Vlong (Int64.repr ?l1))])) =>
  let s := ist_bytes R sb1 so1 l1 in
  let b2 := lazymatch a2 with Evar ?i2 _ => constr:(bf i2) end in
  let r2 := find_mb R b2 O in
  lazymatch r2 with (?n2, mb _ _ _ (cmv [(Mptr, Vptr ?sb2 (Ptrofs.repr ?so2)); (Mint64, Vlong (Int64.repr ?l2))])) =>
  let t := ist_bytes R sb2 so2 l2 in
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
  end end end end.

(** The regions [W ++ RO] a callee is given, out of the caller's list. *)
Ltac pre_seps Hm :=
  lazymatch goal with |- ?mm |= seps ?WR =>
  lazymatch type of Hm with minv _ _ ?R _ =>
    let WR' := eval cbn [app] in WR in
    let F := rm_all WR' R in
    change (mm |= seps WR'); apply (minv_seps_pre _ _ R _ WR' F Hm); cbn [app]; perm_solve
  end end.

(** After the call: the new list [W' ++ RO ++ F]. *)
Ltac post_call Hm Hs Hu W RO :=
  lazymatch type of Hm with minv _ _ ?R _ =>
    let WR := eval cbn [app] in (W ++ RO) in
    let F := rm_all WR R in
    let Hp := fresh "Hp" in
    assert (Hp : Permutation R (W ++ RO ++ F)) by (cbn [app]; perm_solve);
    let Hm' := fresh "Hm" in
    pose proof (minv_call_w _ _ _ _ _ W RO _ F Hm Hp Hs) as Hm';
    clear Hp Hm Hs
  end.

Ltac fp_tac := repeat (apply fp_eqv_cons; [apply fp_mb; first [reflexivity | rewrite !length_map; first [reflexivity | unfold rplc; rewrite !length_app, length_firstn, length_skipn; lia]] |]); apply fp_eqv_nil.

Ltac bdec2 := first [ solve [bdec]
  | solve [repeat (match goal with H : Int.eq ?a ?b = _ |- context [Int.eq ?a ?b] => rewrite H end); cbn [negb andb orb]; reflexivity] ].
Ltac split_ifd2 :=
  first [ apply r_if_t; [bdec2 |]
        | apply r_if_f; [bdec2 |]
        | split_if; try (match goal with
                         | H : true = false |- _ => discriminate H
                         | H : false = true |- _ => discriminate H end) ].

Ltac stemps := lazymatch goal with |- temps ?le _ => lazymatch goal with H : temps le _ |- _ => solve_temps H end end.

Ltac hrun_nl := repeat (first [lazymatch goal with |- reaches (State _ (Sloop _ _) _ _ _ _) _ => fail | _ => idtac end; first [step | hcall | split_ifd]]).

Ltac call_ist2g :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _ist2 _) (Eaddrof (Evar ?rid _) _ :: _)) _ _ ?le ?mm) _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  let i := find_mb R constr:(bf rid) O in
  lazymatch i with (?n, mb ?pp _ _ (cmv ?c)) =>
  lazymatch goal with Hc : length (cmv c) = 16%nat |- _ =>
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
    specialize (Hm' ltac:(intros ?b ?o [? _] Hv; subst; lazymatch goal with Hfx : forall id : ident, In id _ -> _ |- _ => apply Hfx in Hv; [contradiction|simpl; tauto] end)); clear Hu;
    cbn [set_nth] in Hm'; clear Hc; vnorm_in Hm';
    try (lazymatch type of Hm' with context [mb _ (_ rid) _ (cmv [_; (Mint64, Vlong (Int64.repr ?z))])] =>
      tryif (match z with context [?y] => is_var y end) then idtac
      else (let z' := eval vm_compute in z in change z with z' in Hm') end);
    lazymatch type of Hm' with context [mb _ (_ rid) _ (cmv ?c')] =>
      assert (length (cmv c') = 16%nat) by reflexivity end ]
  end end end.

Record lx := mkLx { l_n : list cell; l_v : list cell; l_bl : list cell; l_13 : list cell; l_14 : list cell;
  l_15 : list cell; l_16 : list cell; l_17 : list cell; l_18 : list cell; l_19 : list cell; l_20 : list cell; l_21 : list cell }.

Definition EXT (bf : ident -> block) (c : lx) : list massert :=
  [mb Freeable (bf _n) 0 (cmv (l_n c)); mb Freeable (bf _v) 0 (cmv (l_v c)); mb Freeable (bf _body_len) 0 (cmv (l_bl c));
   mb Freeable (bf __res__13) 0 (cmv (l_13 c)); mb Freeable (bf __res__14) 0 (cmv (l_14 c));
   mb Freeable (bf __res__15) 0 (cmv (l_15 c)); mb Freeable (bf __res__16) 0 (cmv (l_16 c));
   mb Freeable (bf __res__17) 0 (cmv (l_17 c)); mb Freeable (bf __res__18) 0 (cmv (l_18 c));
   mb Freeable (bf __res__19) 0 (cmv (l_19 c)); mb Freeable (bf __res__20) 0 (cmv (l_20 c));
   mb Freeable (bf __res__21) 0 (cmv (l_21 c))].

Definition lxok (c : lx) : Prop :=
  length (cmv (l_n c)) = 16%nat /\ length (cmv (l_v c)) = 16%nat /\ (exists v, l_bl c = [(Mint64, v)]) /\
  length (cmv (l_13 c)) = 16%nat /\ length (cmv (l_14 c)) = 16%nat /\ length (cmv (l_15 c)) = 16%nat /\
  length (cmv (l_16 c)) = 16%nat /\ length (cmv (l_17 c)) = 16%nat /\ length (cmv (l_18 c)) = 16%nat /\
  length (cmv (l_19 c)) = 16%nat /\ length (cmv (l_20 c)) = 16%nat /\ length (cmv (l_21 c)) = 16%nat.

(** The footprint side condition of [minv_call_w]: written regions are
    either fresh locals or inside the frame [fpw]. *)
Ltac fpw_tac :=
  let b := fresh "b" in let o := fresh "o" in let Hf := fresh "Hf" in let Hv := fresh "Hv" in
  intros b o Hf Hv; cbn [seps m_footprint mb sepconj pure] in Hf;
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => destruct H end;
  lazymatch type of Hf with b = _ /\ _ =>
    let Ho := fresh "Ho" in destruct Hf as [-> Ho];
    first [ exfalso; match goal with Hfr : ~ Mem.valid_block _ ?b' |- _ => apply Hfr; exact Hv end
          | match goal with H : forall o, _ <= o < _ -> ?fp ?b' o |- ?fp ?b' _ => apply H end;
            rewrite ?length_map in Ho; try rewrite cmv_length in Ho; try unfold HdBase.h1cH in Ho; try unfold h1cells in Ho;
            try unfold hdng_c in Ho; simpl in Ho; lia ] end.

(** Rebuild the memory invariant after a call that rewrote its regions. *)
Ltac post_w Hm Hs Hu :=
  lazymatch type of Hm with minv ?m0 ?fpw ?R _ =>
  lazymatch type of Hu with Mem.unchanged_on (fun b o => ~ m_footprint (seps ?W) b o) _ _ =>
  lazymatch type of Hs with _ |= seps ?W' =>
    let F := rm_all W R in
    let Hp := fresh "Hp" in
    assert (Hp : Permutation R (W ++ [] ++ F)) by (cbn [app]; perm_solve);
    let Hm' := fresh "Hn" in
    let Hq1 := fresh "Hq" in assert (Hq1 : fp_eqv W W') by (fp_tac);
    let Hq2 := fresh "Hq" in assert (Hq2 : forall b o, m_footprint (seps W) b o -> Mem.valid_block m0 b -> fpw b o) by (fpw_tac);
    pose proof (minv_call_w _ _ _ _ _ W [] W' F Hm Hp Hs Hq1 Hu Hq2) as Hm'; clear Hq1 Hq2;
    clear Hp Hm Hs Hu; cbn [app] in Hm'; rename Hm' into Hm
  end end end.

Lemma and1_nf fl : Int.and fl (Int.repr 1) = Int.repr (if iand fl 1 then 1 else 0).
Proof.
  unfold iand.
  assert (E : Int.and fl (Int.repr 1) = Int.repr (Int.unsigned fl mod 2)).
  { unfold Int.and. f_equal. change (Int.unsigned (Int.repr 1)) with (Z.ones 1). apply Z.land_ones. lia. }
  rewrite E. pose proof (Z.mod_pos_bound (Int.unsigned fl) 2 ltac:(lia)).
  assert (Int.unsigned fl mod 2 = 0 \/ Int.unsigned fl mod 2 = 1) as [H1|H1] by lia; rewrite H1; reflexivity.
Qed.

(** The arguments and regions of a contract call, read off the goal. *)
Ltac cgoal k :=
  lazymatch goal with |- reaches (State ?f (Scall ?oid _ _) ?k0 ?en ?le _) _ => constr:(Kcall oid f en le k0) end.

Ltac fin_call Hm :=
  let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
  let le' := fresh "le" in let HL' := fresh "HL" in
  intros v m' [-> [Hs Hu]] le' HL'; cbn [opt_upd] in HL'; norm_temps HL';
  try (match goal with HL0 : temps _ _ |- _ => tryif constr_eq HL0 HL' then fail else clear HL0 end);
  repeat match type of Hs with context [h1cells ?st ?fl ?cl ?bl ?nx ?ec (Int.repr (-2)) ?es] =>
    change (h1cells st fl cl bl nx ec (Int.repr (-2)) es) with (HdBase.h1cH st nx ec es fl cl bl) in Hs end;
  repeat match type of Hu with context [h1cells ?st ?fl ?cl ?bl ?nx ?ec (Int.repr (-2)) ?es] =>
    change (h1cells st fl cl bl nx ec (Int.repr (-2)) es) with (HdBase.h1cH st nx ec es fl cl bl) in Hu end;
  try unfold istc in Hs, Hu;
  post_w Hm Hs Hu.

Ltac pre_c Hm :=
  repeat match goal with |- context [HdBase.h1cH ?st ?nx ?ec ?es ?fl ?cl ?bl] =>
    change (HdBase.h1cH st nx ec es fl cl bl) with (h1cells st fl cl bl nx ec (Int.repr (-2)) es) end;
  try unfold RO; try unfold g2_regions; cbn [app map lits2]; try unfold istc;
  repeat match goal with |- context [h1cells ?st ?fl ?cl ?bl ?nx ?ec (Int.repr (-2)) ?es] =>
    change (h1cells st fl cl bl nx ec (Int.repr (-2)) es) with (HdBase.h1cH st nx ec es fl cl bl) end;
  pre_seps Hm.

Ltac call_cl :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _http_parse_cont_len_header _) _) _ _ ?le ?mm) _ =>
  lazymatch goal with Hcl : cl_ok ?cc |- _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  lazymatch R with context [mb _ _ _ (cmv (HdBase.h1cH _ _ _ _ ?fl _ _))] =>
  lazymatch R with context [mb ?pv (bf _v) 0 (cmv [(Mptr, Vptr ?bs (Ptrofs.repr ?vo)); (Mint64, Vlong (Int64.repr ?l))])] =>
  lazymatch R with context [mb ?pl (bf _body_len) 0 (cmv [(Mint64, Vlong ?blv)])] =>
  lazymatch R with context [mb Writable _ 0 (cmv (hdng_c ?ru ?fo ?fx))] =>
  lazymatch R with context [mb ?q bs ?bo (map Byte ?X)] =>
  let a := off_of vo bo in
  let kk := cgoal tt in
  let nf := constr:(if iand fl 1 then 1 else 0) in
  let Hc := fresh "Hc" in
  pose proof (Hcl kk mm pv (bf _v) 0 pl (bf _body_len) 0 blv nf ru fo fx bs bo q X a l) as Hc;
  specialize (Hc I); specialize (Hc ltac:(solve_perm)); specialize (Hc ltac:(solve_perm));
  specialize (Hc ltac:(exists 0; reflexivity)); specialize (Hc ltac:(exists 0; reflexivity));
  specialize (Hc ltac:(split; [lia|split; lia])); specialize (Hc ltac:(pre_c Hm)); idtac "CLpose";
  let E := fresh "Ecl" in
  destruct (cl_c cc (sub X a l) blv nf ru fo fx) as [[[[[?r ?bl'] ?off] ?len] ?fo'] ?fx'] eqn:E;
  cbv beta iota in Hc;
  eapply r_call_spec with (fd := Internal f_http_parse_cont_len_header);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ rewrite and1_nf; apply call_form; exact Hc | clear Hc; fin_call Hm ]
  end end end end end end end.

Ltac call_conn :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _h1_parse_connection_header _) _) _ _ ?le ?mm) _ =>
  lazymatch goal with Hco : conn_ok ?cc |- _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  lazymatch R with context [mb ?pm ?b1 ?o1 (cmv (HdBase.h1cH ?st ?nx ?ec ?es ?fl ?cl ?bl))] =>
  lazymatch R with context [mb ?pv (bf _v) 0 (cmv [(Mptr, Vptr ?bs (Ptrofs.repr ?vo)); (Mint64, Vlong (Int64.repr ?l))])] =>
  lazymatch R with context [mb ?q bs ?bo (map Byte ?X)] =>
  let a := off_of vo bo in
  let kk := cgoal tt in
  let Hc := fresh "Hc" in
  pose proof (Hco kk mm pm b1 o1 st fl cl bl nx ec (Int.repr (-2)) es pv (bf _v) 0 bs bo q X a l) as Hc;
  specialize (Hc I); specialize (Hc ltac:(solve_perm)); specialize (Hc ltac:(solve_perm));
  specialize (Hc ltac:(solve_perm)); specialize (Hc ltac:(assumption)); specialize (Hc ltac:(exists 0; reflexivity));
  specialize (Hc ltac:(split; [lia|split; lia])); specialize (Hc ltac:(pre_c Hm));
  let E := fresh "Eco" in
  destruct (conn_c cc (sub X a l) fl) as [[?fl' ?len] ?ys] eqn:E;
  cbv beta iota in Hc; let Hys := fresh "Hys" in destruct Hc as [Hys Hc];
  eapply r_call_spec with (fd := Internal f_h1_parse_connection_header);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; exact Hc | clear Hc; fin_call Hm ]
  end end end end end.

Ltac call_upg :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _h1_parse_upgrade_header _) _) _ _ ?le ?mm) _ =>
  lazymatch goal with Hup : upg_ok ?cc |- _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  lazymatch R with context [mb ?pm ?b1 ?o1 (cmv (HdBase.h1cH ?st ?nx ?ec ?es ?fl ?cl ?bl))] =>
  lazymatch R with context [mb ?pv (bf _v) 0 (cmv [(Mptr, Vptr ?bs (Ptrofs.repr ?vo)); (Mint64, Vlong (Int64.repr ?l))])] =>
  lazymatch R with context [mb Writable _ 0 (cmv (hdng_c ?ru ?fo ?fx))] =>
  lazymatch R with context [mb ?q bs ?bo (map Byte ?X)] =>
  let a := off_of vo bo in
  let kk := cgoal tt in
  let Hc := fresh "Hc" in
  pose proof (Hup kk mm pm b1 o1 st fl cl bl nx ec (Int.repr (-2)) es pv (bf _v) 0 bs bo q X a l ru fo fx I
                ltac:(solve_perm) ltac:(solve_perm) ltac:(solve_perm) ltac:(assumption) ltac:(exists 0; reflexivity)
                ltac:(split; [lia|split; lia]) ltac:(pre_c Hm)) as Hc;
  let E := fresh "Eup" in
  destruct (upg_c cc (sub X a l) fl ru fo fx) as [[[[?fl' ?len] ?ys] ?fo'] ?fx'] eqn:E;
  cbv beta iota in Hc; let Hys := fresh "Hys" in destruct Hc as [Hys Hc];
  eapply r_call_spec with (fd := Internal f_h1_parse_upgrade_header);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; exact Hc | clear Hc; fin_call Hm ]
  end end end end end end.

Ltac call_auth :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _http_authority_has_forbidden_char _) _) _ _ ?le ?mm) _ =>
  lazymatch goal with Hau : auth_ok ?cc |- _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  lazymatch R with context [mb ?pv (bf _v) 0 (cmv [(Mptr, Vptr ?bs (Ptrofs.repr ?vo)); (Mint64, Vlong (Int64.repr ?l))])] =>
  lazymatch R with context [mb ?q bs ?bo (map Byte ?X)] =>
  let a := off_of vo bo in
  let kk := cgoal tt in
  let Hc := fresh "Hc" in
  pose proof (Hau kk mm pv (bf _v) 0 bs bo q X a l I ltac:(exists 0; reflexivity)
                ltac:(split; [lia|split; lia]) ltac:(pre_c Hm)) as Hc;
  eapply r_call_spec with (fd := Internal f_http_authority_has_forbidden_char);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; exact Hc | clear Hc; fin_call Hm; let E := fresh "Eau" in destruct (auth_c cc (sub X a l)) eqn:E ]
  end end end end.

Ltac call_te :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _h1_parse_xfer_enc_header _) _) _ _ ?le ?mm) _ =>
  lazymatch goal with Hte : te_ok ?cc |- _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  lazymatch R with context [mb ?pm ?b1 ?o1 (cmv (h1cH ?st ?nx ?ec ?es ?fl ?cl ?bl))] =>
  lazymatch R with context [mb ?pv (bf _v) 0 (cmv [(Mptr, Vptr ?bs (Ptrofs.repr ?vo)); (Mint64, Vlong (Int64.repr ?l))])] =>
  lazymatch R with context [mb ?q bs ?bo (map Byte ?X)] =>
  let a := off_of vo bo in 
  eapply r_call_spec with (fd := Internal f_h1_parse_xfer_enc_header);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; eapply (Hte _ mm pm b1 o1 st fl cl bl nx ec (Int.repr (-2)) es pv (bf _v) 0 bs bo q X a l);
    [ exact I | apply perm_refl | assumption | exists 0; reflexivity | split; [lia|split; lia]
    | change (h1cells st fl cl bl nx ec (Int.repr (-2)) es) with (h1cH st nx ec es fl cl bl);
      unfold RO, g2_regions; cbn [app map lits2]; unfold istc; pre_seps Hm ]
  | fin_call Hm ]
  end end end end end.

Definition sethdr_stmt : statement := (Scall None (Evar _http_set_hdr (Tfunction ((tptr (Tstruct _http_hdr noattr)) :: (Tstruct _ist noattr) :: (Tstruct _ist noattr) :: nil) tvoid cc_default)) ((Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) (Etempvar _t'114 tuint) (tptr (Tstruct _http_hdr noattr))) :: (Evar _n (Tstruct _ist noattr)) :: (Evar _v (Tstruct _ist noattr)) :: nil)).

Lemma hdrs_len bb so l : length (cmv (HdBase.hdrs_c bb so l)) = (32 * length l)%nat.
Proof.
  induction l as [|[[[a b] c] d] l IH]; [reflexivity|].
  unfold HdBase.hdrs_c in *. cbn [flat_map]. rewrite cmv_app, length_app, IH.
  assert (E : length (cmv (HdBase.hdr_cells bb so (a, b, c, d))) = 32%nat) by reflexivity. rewrite E. cbn [length]. lia.
Qed.

Lemma hdrs_snoc bb so l h : HdBase.hdrs_c bb so (l ++ [h]) = HdBase.hdrs_c bb so l ++ HdBase.hdr_cells bb so h.
Proof. unfold HdBase.hdrs_c. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. reflexivity. Qed.

Lemma temps_two le L a va b vb :
  temps le L -> assoc a L = Some va -> assoc b L = Some vb -> temps le [(a, va); (b, vb)].
Proof.
  intros H Ha Hb id v E. cbn [assoc] in E.
  destruct (Pos.eqb id a) eqn:E1; [apply Pos.eqb_eq in E1; subst; inversion E; subst; apply H; exact Ha|].
  destruct (Pos.eqb id b) eqn:E2; [apply Pos.eqb_eq in E2; subst; inversion E; subst; apply H; exact Hb|discriminate].
Qed.

Lemma sethdr_ok (bf : ident -> block) m0 fpw hb ho bb so k le L m F (P : state -> Prop) (hl : list hdrent) ht np nl vp vl :
  temps le L -> assoc _hdr L = Some (Vptr hb (Ptrofs.repr ho)) ->
  assoc _t'114 L = Some (Vint (Int.repr (Z.of_nat (length hl)))) ->
  Z.of_nat (length hl) <= Int.max_unsigned ->
  (8 | ho) -> Mem.valid_block m0 hb -> ~ Mem.valid_block m0 (bf _n) -> ~ Mem.valid_block m0 (bf _v) ->
  (forall o, ho <= o < ho + Z.of_nat (length (cmv (HdBase.hdrs_c bb so hl) ++ ht)) -> fpw hb o) ->
  (32 <= length ht)%nat ->
  minv m0 fpw (mb Writable hb ho (cmv (HdBase.hdrs_c bb so hl) ++ ht) ::
               mb Freeable (bf _n) 0 (cmv (istc bb (so + np) nl)) :: mb Freeable (bf _v) 0 (cmv (istc bb (so + vp) vl)) :: F) m ->
  (forall le' m', temps le' L ->
     minv m0 fpw (mb Writable hb ho (cmv (HdBase.hdrs_c bb so (hl ++ [(np, nl, vp, vl)])) ++ skipn 32 ht) ::
               mb Freeable (bf _n) 0 (cmv (istc bb (so + np) nl)) :: mb Freeable (bf _v) 0 (cmv (istc bb (so + vp) vl)) :: F) m' ->
     reaches (State fmain Sskip k (env_of bf) le' m') P) ->
  reaches (State fmain sethdr_stmt k (env_of bf) le m) P.
Proof.
  intros HL Eh Et Hnu Ah Vh Fn Fv Hfp H32 Hm Hk.
  pose proof (mb_bounds _ _ _ _ _ (sep_proj1 _ _ _ (minv_seps _ _ _ _ Hm))) as [B1 B2].
  rewrite length_app, hdrs_len in B2.
  rewrite <- (firstn_skipn 32 ht) in Hm.
  apply minv_split3 in Hm. rewrite hdrs_len, length_firstn in Hm.
  replace (Init.Nat.min 32 (length ht)) with 32%nat in Hm by lia.
  unfold sethdr_stmt. pose proof (temps_two _ _ _ _ _ _ HL Eh Et) as HL2.
  remember (length hl) as n eqn:En.
  assert (Ea : Ptrofs.add (Ptrofs.repr ho) (Ptrofs.mul (Ptrofs.repr 32) (Ptrofs.of_intu (Int.repr (Z.of_nat n))))
               = Ptrofs.repr (ho + Z.of_nat (32 * n))).
  { unfold Ptrofs.add, Ptrofs.mul, Ptrofs.of_intu, Ptrofs.of_int.
    rewrite Int.unsigned_repr by lia.
    rewrite (Ptrofs.unsigned_repr 32) by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
    rewrite (Ptrofs.unsigned_repr (Z.of_nat n)) by (unfold Ptrofs.max_unsigned; lia).
    rewrite (Ptrofs.unsigned_repr ho) by (unfold Ptrofs.max_unsigned; lia).
    rewrite (Ptrofs.unsigned_repr (32 * Z.of_nat n)) by (unfold Ptrofs.max_unsigned; lia).
    f_equal; lia. }
  unfold istc in Hm.
  eapply r_call_spec with (fd := Internal f_http_set_hdr); [exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ].
  - match goal with |- context [Ptrofs.repr (ho + ?z * Z.of_nat n)] =>
      replace (ho + z * Z.of_nat n) with (ho + Z.of_nat (32 * n)) by (replace z with 32 by (vm_compute; reflexivity); lia) end.
    apply call_form.
    eapply (set_hdr_spec _ _ Writable hb (ho + Z.of_nat (32 * n)) (firstn 32 ht) Freeable (bf _n) 0 Freeable (bf _v) 0
              bb (Ptrofs.repr (so + np)) (Int64.repr nl) bb (Ptrofs.repr (so + vp)) (Int64.repr vl)).
    + exact I.
    + apply perm_refl.
    + rewrite length_firstn; lia.
    + apply Z.divide_add_r; [exact Ah|]. exists (4 * Z.of_nat n). lia.
    + exists 0; reflexivity.
    + exists 0; reflexivity.
    + intro E; rewrite E in Vh; contradiction.
    + intro E; rewrite E in Vh; contradiction.
    + pre_seps Hm.
  - intros v m' [-> [Hs Hu]] le' HL'. cbn [opt_upd] in HL'.
    assert (Hp : Permutation
      (mb Writable hb ho (cmv (HdBase.hdrs_c bb so hl)) :: mb Writable hb (ho + Z.of_nat (32 * n)) (firstn 32 ht) ::
       mb Writable hb (ho + Z.of_nat (32 * n) + Z.of_nat 32) (skipn 32 ht) ::
       mb Freeable (bf _n) 0 (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + np))); (Mint64, Vlong (Int64.repr nl))]) ::
       mb Freeable (bf _v) 0 (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + vp))); (Mint64, Vlong (Int64.repr vl))]) :: F)
      ([mb Writable hb (ho + Z.of_nat (32 * n)) (firstn 32 ht)] ++ [] ++
       (mb Writable hb ho (cmv (HdBase.hdrs_c bb so hl)) ::
       mb Writable hb (ho + Z.of_nat (32 * n) + Z.of_nat 32) (skipn 32 ht) ::
       mb Freeable (bf _n) 0 (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + np))); (Mint64, Vlong (Int64.repr nl))]) ::
       mb Freeable (bf _v) 0 (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + vp))); (Mint64, Vlong (Int64.repr vl))]) :: F)))
      by (cbn [app]; apply perm_swap).
    pose proof (minv_call_w _ _ _ _ _ _ _ _ _ Hm Hp Hs) as Hm'.
    specialize (Hm' ltac:(apply fp_eqv_cons; [apply fp_mb; rewrite length_firstn; change (length (cmv _)) with 32%nat; lia|apply fp_eqv_nil]) Hu).
    specialize (Hm' ltac:(intros b o Hf _; cbn [seps m_footprint mb sepconj pure] in Hf;
                          destruct Hf as [[-> Ho]|[]]; apply Hfp; rewrite length_app, hdrs_len, <- En; rewrite length_firstn in Ho; lia)).
    clear Hm Hs Hu Hp. cbn [app] in Hm'.
    apply (minv_perm _ _ _ _ _ (perm_swap _ _ _)) in Hm'.
    apply Hk; [exact HL'|].
    rewrite hdrs_snoc, cmv_app, <- app_assoc.
    replace (cmv (HdBase.hdr_cells bb so (np, nl, vp, vl)))
      with (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + np))); (Mint64, Vlong (Int64.repr nl));
                 (Mptr, Vptr bb (Ptrofs.repr (so + vp))); (Mint64, Vlong (Int64.repr vl))]) by reflexivity.
    unfold istc.
    apply minv_merge3; [lia | | ].
    + rewrite !length_app, hdrs_len, length_skipn, <- En. change (length (cmv _)) with 32%nat. lia.
    + rewrite hdrs_len, <- En. change (Z.of_nat (length (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + np))); (Mint64, Vlong (Int64.repr nl));
                 (Mptr, Vptr bb (Ptrofs.repr (so + vp))); (Mint64, Vlong (Int64.repr vl))]))) with 32. exact Hm'.
Qed.

Ltac call_sethdr :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall None (Evar _http_set_hdr _) _) _ _ ?le ?mm) _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  repeat match type of Hm with context [Ptrofs.repr (?a + ?b + ?c)] =>
    replace (a + b + c) with (a + (b + c)) in Hm by lia end;
  lazymatch R with context [mb Writable ?hb ?ho (cmv (HdBase.hdrs_c ?bb ?so ?hl) ++ ?ht)] =>
  lazymatch type of Hm with context [mb Freeable (bf _n) 0 (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + ?np))); (Mint64, Vlong (Int64.repr ?nl))])] =>
  lazymatch type of Hm with context [mb Freeable (bf _v) 0 (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + ?vp))); (Mint64, Vlong (Int64.repr ?vl))])] =>
  lazymatch type of Hm with minv ?m0 ?fpw ?R2 _ =>
  let W := constr:([mb Writable hb ho (cmv (HdBase.hdrs_c bb so hl) ++ ht);
                    mb Freeable (bf _n) 0 (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + np))); (Mint64, Vlong (Int64.repr nl))]);
                    mb Freeable (bf _v) 0 (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + vp))); (Mint64, Vlong (Int64.repr vl))])]) in
  let F := rm_all W R2 in
  let Hp := fresh "Hp" in
  assert (Hp : Permutation R2 (W ++ F)) by (cbn [app]; perm_solve);
  apply (minv_perm _ _ _ _ _ Hp) in Hm; clear Hp; cbn [app] in Hm;
  eapply (sethdr_ok bf m0 fpw hb ho bb so _ _ L _ F _ hl ht np nl vp vl HL);
  [ reflexivity
  | lazymatch goal with H : Z.of_nat (length hl) = _ |- _ => rewrite H end; reflexivity
  | lazymatch goal with H : Z.of_nat (length hl) = _ |- _ => rewrite H end;
    lazymatch goal with Hh : 0 <= _ < Int.unsigned ?hn |- _ => pose proof (Int.unsigned_range_2 hn); lia end
  | assumption
  | assumption
  | assumption
  | assumption
  | let o := fresh "o" in let Ho := fresh "Ho" in intros o Ho;
    lazymatch goal with H : forall o, _ <= o < _ + 32 * Int.unsigned _ -> _ |- _ => apply H end;
    rewrite length_app, hdrs_len in Ho; lia
  | lia
  | unfold istc; exact Hm
  | let le' := fresh "le" in let m' := fresh "m" in let HL' := fresh "HL" in let Hm' := fresh "Hm" in
    intros le' m' HL' Hm'; try clear HL; try clear Hm ]
  end end end end end.

Lemma hdr_v_fact m p hb ho bb so hl ht i np nl hp hln :
  m |= mb p hb ho (cmv (HdBase.hdrs_c bb so hl) ++ ht) ->
  nth_error hl i = Some (np, nl, hp, hln) ->
  m |= mb p hb (ho + 32 * Z.of_nat i + 16) (cmv [(Mptr, Vptr bb (Ptrofs.repr (so + hp))); (Mint64, Vlong (Int64.repr hln))]).
Proof.
  intros H E.
  pose proof (nth_error_split _ _ E) as (l1 & l2 & -> & Hl1).
  assert (Hs : HdBase.hdrs_c bb so (l1 ++ (np, nl, hp, hln) :: l2) =
               HdBase.hdrs_c bb so l1 ++ HdBase.hdr_cells bb so (np, nl, hp, hln) ++ HdBase.hdrs_c bb so l2)
    by (unfold HdBase.hdrs_c; rewrite flat_map_app; reflexivity).
  assert (H' : m |= mb p hb ho (cmv (HdBase.hdrs_c bb so l1 ++ HdBase.hdr_cells bb so (np, nl, hp, hln) ++ HdBase.hdrs_c bb so l2) ++ ht))
    by (rewrite <- Hs; exact H). clear H; rename H' into H. rewrite !cmv_app in H.
  set (N := cmv [(Mptr, Vptr bb (Ptrofs.repr (so + np))); (Mint64, Vlong (Int64.repr nl))]) in *.
  set (V := cmv [(Mptr, Vptr bb (Ptrofs.repr (so + hp))); (Mint64, Vlong (Int64.repr hln))]).
  change (cmv (HdBase.hdr_cells bb so (np, nl, hp, hln))) with (N ++ V) in H.
  replace ((cmv (HdBase.hdrs_c bb so l1) ++ (N ++ V) ++ cmv (HdBase.hdrs_c bb so l2)) ++ ht)
    with ((cmv (HdBase.hdrs_c bb so l1) ++ N) ++ V ++ (cmv (HdBase.hdrs_c bb so l2) ++ ht)) in H
    by (rewrite <- !app_assoc; reflexivity).
  apply mb_sub in H. rewrite length_app, hdrs_len in H.
  replace (ho + 32 * Z.of_nat i + 16) with (ho + Z.of_nat (32 * length l1 + length N)).
  - exact H.
  - subst N. change (length (cmv _)) with 16%nat. lia.
Qed.

Lemma ptr_idx ho i :
  0 <= ho -> 0 <= i <= Int.max_signed -> ho + 32 * i + 16 < Ptrofs.modulus ->
  Ptrofs.add (Ptrofs.add (Ptrofs.repr ho) (Ptrofs.mul (Ptrofs.repr 32) (Ptrofs.of_ints (Int.repr i)))) (Ptrofs.repr 16)
  = Ptrofs.repr (ho + 32 * Z.of_nat (Z.to_nat i) + 16).
Proof.
  intros H1 H2 H3. rewrite Z2Nat.id by lia.
  unfold Ptrofs.of_ints. rewrite Int.signed_repr by (pose proof Int.min_signed_neg; lia).
  assert (Hm : Ptrofs.max_unsigned = Ptrofs.modulus - 1) by reflexivity.
  assert (Hmod : Ptrofs.modulus = 18446744073709551616) by reflexivity.
  rewrite Ptrofs.add_assoc.
  replace (Ptrofs.mul (Ptrofs.repr 32) (Ptrofs.repr i)) with (Ptrofs.repr (32 * i))
    by (unfold Ptrofs.mul; rewrite !Ptrofs.unsigned_repr by lia; reflexivity).
  replace (Ptrofs.add (Ptrofs.repr (32 * i)) (Ptrofs.repr 16)) with (Ptrofs.repr (32 * i + 16))
    by (unfold Ptrofs.add; rewrite !Ptrofs.unsigned_repr by lia; reflexivity).
  unfold Ptrofs.add; rewrite !Ptrofs.unsigned_repr by lia. f_equal; lia.
Qed.

Lemma int_eq_m1 z b : -1 <= z <= Int.max_signed -> Int.eq (Int.repr z) (Int.neg (Int.repr 1)) = b -> (z =? -1) = b.
Proof.
  intros Hz H. change (Int.neg (Int.repr 1)) with (Int.repr (-1)) in H.
  rewrite int_eq_repr_s in H; [exact H | pose proof Int.min_signed_neg; lia | vm_compute; split; congruence].
Qed.

Ltac call_isteqi_host :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _isteqi _) [Evar _v _; Efield _ _ _]) _ _ ?le ?mm) _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  let r1 := find_mb R constr:(bf _v) O in
  lazymatch r1 with (?n1, mb _ _ _ (cmv [(Mptr, Vptr ?sb1 (Ptrofs.repr ?so1)); (Mint64, Vlong (Int64.repr ?l1))])) =>
  let s := ist_bytes R sb1 so1 l1 in
  lazymatch R with context [mb ?pt ?hb ?ho (cmv (HdBase.hdrs_c ?bb ?so ?hl) ++ ?ht)] =>
  let rt := find_mb R hb O in
  lazymatch rt with (?nt, _) =>
  lazymatch goal with Enth : nth_error hl ?i = Some (?np, ?nl, ?hp, ?hln) |- _ =>
  lazymatch R with context [mb _ bb so (map Byte ?x)] =>
  let rl := find_mb R constr:(b_ist_lc) O in
  lazymatch rl with (?nlc, _) =>
  eapply r_call_spec with (fd := Internal f_isteqi);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ lazymatch goal with |- context [match ?t with Some co => co_sizeof co | None => 0 end] =>
      replace (match t with Some co => co_sizeof co | None => 0 end) with 32 by (vm_compute; reflexivity) end;
    first [ rewrite ptr_idx by lia
          | match goal with |- context [Ptrofs.repr (?h + (32 * ?j + 16))] =>
              replace (h + (32 * j + 16)) with (h + 32 * Z.of_nat (Z.to_nat j) + 16) by (rewrite Z2Nat.id by lia; lia) end ];
    apply call_form; eapply (isteqi_call _ _ _ _ _ _ sb1 so1 bb (so + hp) s (sub x hp hln) l1 hln);
      [ exact I | first [reflexivity | symmetry; apply sub_len; lia] | symmetry; apply sub_len; lia
      | mb_of_idx Hm n1 | exists 0; reflexivity
      | apply (hdr_v_fact _ _ hb ho bb so hl ht _ np nl hp hln); [mb_of_idx Hm nt | exact Enth]
      | apply Z.divide_add_r; [apply Z.divide_add_r; [assumption | exists (4 * Z.of_nat i); lia] | exists 2; reflexivity]
      | ist_fact Hm R | ist_fact Hm R | mb_of_idx Hm nlc ]
  | let v := fresh "v" in let m' := fresh "m" in let Hu := fresh "Hu" in let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [-> Hu] le' HL'; cbn [opt_upd] in HL'; norm_temps HL';
    let Hm' := fresh "Hm" in pose proof (minv_ro _ _ _ _ _ Hm Hu) as Hm'; clear Hm Hu HL;
    let E := fresh "Eq" in destruct (ieqb s (sub x hp hln)) eqn:E ]
  end end end end end end end.

Ltac perm_solve_u :=
  repeat lazymatch goal with
  | |- Permutation ?l ?l => reflexivity
  | |- Permutation (?a :: ?l) ?r =>
      let rec go i := lazymatch i with
        | 60%nat => fail 1
        | _ => first [ apply (perm_cons_nth a l r i); [reflexivity|]; cbn [rm_nth] | go (S i) ] end in
      first [ let i := find_idx a r O in apply (perm_cons_nth a l r i); [reflexivity|]; cbn [rm_nth] | go O ]
  end.

Lemma nb_rplc x a ys l : length ys = Z.to_nat l -> 0 <= a -> 0 <= l -> a + l <= Z.of_nat (length x) ->
  nb (rplc x a ys) = nb x.
Proof.
  intros H1 H2 H3 H4. unfold nb, rplc. rewrite !length_app, length_firstn, length_skipn. f_equal. lia.
Qed.

Ltac nb_rplc_tac :=
  repeat match goal with |- context [nb (rplc ?x ?a ?ys)] =>
    lazymatch goal with Hys : length ys = Z.to_nat ?l |- _ =>
      rewrite (nb_rplc x a ys l Hys) by (unfold nb in *; lia) end end.

Ltac get_cells R b := let r := find_mb R b O in lazymatch r with (_, mb _ _ _ (cmv ?c)) => c end.

Ltac hs_simpl := cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl
  hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd hset_fl hset_len hset_idx hadd hlbl_id].

Ltac fin_exit :=
  lazymatch goal with |- reaches (State _ _ _ _ ?le ?mm) _ =>
  lazymatch goal with Hm : minv _ _ ?R mm, HL : temps le _ |- _ =>
  apply reaches_now; cbv beta; exists le, mm; split;
  [ first [ reflexivity
          | hs_simpl; unfold atl; do 2 eexists; split;
            [vm_compute; reflexivity | right; eexists; split; [|reflexivity]; cbn [call_cont]; assumption] ]
    | ];
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  let cn := get_cells R constr:(bf _n) in let cv := get_cells R constr:(bf _v) in
  let cbl := get_cells R constr:(bf _body_len) in
  let c13 := get_cells R constr:(bf __res__13) in let c14 := get_cells R constr:(bf __res__14) in
  let c15 := get_cells R constr:(bf __res__15) in let c16 := get_cells R constr:(bf __res__16) in
  let c17 := get_cells R constr:(bf __res__17) in let c18 := get_cells R constr:(bf __res__18) in
  let c19 := get_cells R constr:(bf __res__19) in let c20 := get_cells R constr:(bf __res__20) in
  let c21 := get_cells R constr:(bf __res__21) in let c26 := get_cells R constr:(bf __res__26) in
  let ht := lazymatch R with context [mb _ _ _ (cmv (HdBase.hdrs_c _ _ _) ++ ?ht)] => ht end in
  exists (mkLx cn cv cbl c13 c14 c15 c16 c17 c18 c19 c20 c21); split;
  [ (unfold lxok; cbn [l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21];
     repeat split; first [reflexivity | assumption | eexists; reflexivity])
  | unfold HdBase.RELH; split;
    [ (unfold HdBase.TLH; hs_simpl; nb_rplc_tac; solve_temps HL)
    | exists c26, ht; split;
      [ (unfold HdBase.RPH, EXT, g2_regions; hs_simpl;
         cbn [app lit_regions map km_tab lits2 l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21];
         eapply minv_perm; [|exact Hm]; perm_solve_u; fail)
      | split; [assumption | hs_simpl; rewrite ?length_skipn; lia] ] ] ]
  end end.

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

Local Notation e := (env_of bf).
Local Notation RELH := (HdBase.RELH bf m0 fpw Rother bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0).
Local Notation POSTH := (HdBase.POSTH kc bf m0 fpw Rother bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0).
Local Notation atl := (HdBase.atl kc bf).
Local Notation TLH := (HdBase.TLH bb so x vslp hnum bm om hb ho sk).
Local Notation RPH := (HdBase.RPH bf bb so x pbuf bm om h_state h_next h_ec h_es hb ho rules sl0).
Local Notation WFH := (HdBase.WFH x hnum sk).


Lemma trim1_loop f s c26 ht R2 k le m P i :
  f = Z.to_nat (heol s - i) -> 0 <= i <= heol s -> 0 <= sk -> sk + heol s <= nb x ->
  temps le (TLH (hset_sov s i)) -> minv m0 fpw (RPH s c26 ht ++ R2) m ->
  (forall le', temps le' (TLH (hset_sov s (trim1 sk x f i (heol s)))) -> reaches (State fmain Sskip k e le' m) P) ->
  reaches (State fmain (Sloop trim1_body Sskip) k e le m) P.
Proof.
  pose proof Hbuf as [Hb1 Hb2].
  revert i le. induction f as [|f IH]; intros i le Ef Hi Hsk Hn HL Hm Hk; unfold TLH, RPH in *; cbn [app lit_regions map km_tab] in Hm;
    cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl hset_sov] in HL, Hk;
    unfold nb in *; unfold trim1_body; step.
  - hrun2.
    all: apply Hk; cbn [trim1]; lazymatch goal with H : temps _ _ |- _ => solve_temps H end.
  - hrun_nl.
    all: lazymatch goal with Hc : negb _ = ?b |- _ =>
      first
        [ eapply (IH (i + 1)); [lia|lia|lia|lia| cbn [hpi hsol hcol hsov heol hhc hst hidx hset_sov]; stemps
          | cbn [app lit_regions map km_tab]; exact Hm |];
          intros le' HL'; apply Hk; cbn [trim1]; unfold cls, bat; rewrite Hc;
          rewrite (proj2 (Z.ltb_lt i (heol s))) by lia; exact HL'
        | apply Hk; cbn [trim1]; unfold cls, bat; rewrite Hc;
          first [rewrite (proj2 (Z.ltb_lt i (heol s))) by lia | rewrite (proj2 (Z.ltb_ge i (heol s))) by lia];
          cbn [andb]; stemps ] end.
Qed.

Lemma trim2_loop f s c26 ht R2 k le m P ev :
  f = Z.to_nat (ev - hsov s) -> 0 <= hsov s <= ev -> 1 <= ev -> 0 <= sk -> sk + ev <= nb x ->
  temps le (TLH (hset_eol s ev)) -> minv m0 fpw (RPH s c26 ht ++ R2) m ->
  (forall le', temps le' (TLH (hset_eol s (trim2 sk x f ev (hsov s)))) -> reaches (State fmain Sskip k e le' m) P) ->
  reaches (State fmain (Sloop trim2_body Sskip) k e le m) P.
Proof.
  pose proof Hbuf as [Hb1 Hb2].
  revert ev le. induction f as [|f IH]; intros ev le Ef Hi H1 Hsk Hn HL Hm Hk; unfold TLH, RPH in *; cbn [app lit_regions map km_tab] in Hm;
    cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl hset_eol] in HL, Hk;
    unfold nb in *; unfold trim2_body; step.
  - hrun2.
    all: apply Hk; cbn [trim2]; stemps.
  - hrun_nl.
    all: cbn [trim2] in Hk; replace (sk + ev - 1) with (sk + (ev - 1)) in Hk by lia; unfold cls, bat in Hk.
    all: first
      [ lazymatch goal with Hc : negb _ = true |- _ =>
          eapply (IH (ev - 1)); [lia|lia|lia|lia|lia| cbn [hpi hsol hcol hsov heol hhc hst hidx hset_eol]; stemps
          | cbn [app lit_regions map km_tab]; exact Hm |];
          intros le' HL'; apply Hk; rewrite Hc;
          rewrite (proj2 (Z.ltb_lt (hsov s) (ev - 1))) by lia; exact HL' end
      | apply Hk; rewrite ?(proj2 (Z.ltb_ge (hsov s) (ev - 1))) by lia;
        lazymatch goal with Hc : negb _ = false |- _ => rewrite Hc | _ => idtac end;
        rewrite ?andb_false_r, ?andb_false_l; stemps ].
Qed.

Lemma tail_ok s k le m :
  call_cont k = kc -> 0 <= sk <= hpi s -> hpi s < nb x -> 0 <= hst s <= 30 ->
  RELH s le m ->
  reaches (State fmain ch_tail k e le m) (POSTH (htail sk x s)).
Proof.
  intros Hk Hp1 Hp2 Hst [HL (c26 & ht & Hm & Hc26 & Hht)].
  unfold HdBase.TLH in HL; unfold HdBase.RPH in Hm; cbn [app lit_regions map km_tab] in Hm.
  pose proof Hbuf as [Hb1 Hb2]. pose proof Hom as (Ho1 & Ho2 & Ho3). unfold nb in *.
  unfold htail, ch_tail. cbv [heat sgn bat].
  hrun2.
  all: fin_hlabel.
Qed.

End HD.

Section HCH.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int).
Variables (hb : block) (ho : Z).
Variable rules : int.
Variables (sk : Z) (sl0 : sls).
Variable cc : ccs.
Variable Rx : list massert.
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hbuf : 0 <= so /\ so + nb x < Ptrofs.modulus.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
Hypothesis Hfp_hdng : forall o, 0 <= o < 12 -> fpw b_hdng o.
Hypothesis Hfp_buf : forall o, so <= o < so + nb x -> fpw bb o.
Hypothesis Hfp_hdr : forall o, ho <= o < ho + 32 * Int.unsigned hnum -> fpw hb o.
Hypothesis Hhb : Mem.valid_block m0 hb.
Hypothesis Hho : (8 | ho).
Hypothesis Hhob : 0 <= ho /\ ho + 32 * Int.unsigned hnum < Ptrofs.modulus.
Hypothesis Hhn : Int.unsigned hnum <= Int.max_signed.
Hypothesis Hxlen : nb x <= Int.max_signed.
Hypothesis Hfr_sl : ~ Mem.valid_block m0 (bf _sl).
Hypothesis Hfr_26 : ~ Mem.valid_block m0 (bf __res__26).
Hypothesis Hpbuf : perm_order pbuf Writable.
Hypothesis Hfr_x : forall id, In id [_n; _v; _body_len; __res__13; __res__14; __res__15; __res__16; __res__17;
                                    __res__18; __res__19; __res__20; __res__21] -> ~ Mem.valid_block m0 (bf id).
Hypothesis Hte : te_ok cc.
Hypothesis Hcl : cl_ok cc.
Hypothesis Hconn : conn_ok cc.
Hypothesis Hupg : upg_ok cc.
Hypothesis Hauth : auth_ok cc.

Local Notation e := (env_of bf).
Local Notation RELHx R X := (HdBase.RELH bf m0 fpw R bb so X pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0).
Local Notation atl := (HdBase.atl kc bf).
Local Notation TLH := (HdBase.TLH bb so x vslp hnum bm om hb ho sk).
Local Notation RPHx X := (HdBase.RPH bf bb so X pbuf bm om h_state h_next h_ec h_es hb ho rules sl0).
Local Notation WFH := (HdBase.WFH x hnum sk).



Definition RELCx (X : list byte) (s : hs) (le : temp_env) (m : mem) : Prop :=
  exists c, lxok c /\ RELHx (EXT bf c ++ g2_regions ++ Rx) X s le m.

(** Where the block from the check of unregistered names on ends: after
    the loop ([DSkip], [DAdd], with the new table entry), or at a label. *)
Definition CPOST (k : cont) (np nl : Z) (r : dres) (S : state) : Prop :=
  match r with
  | DSkip s' X' => exists le' m', S = State fmain Sskip k e le' m' /\ RELCx X' s' le' m'
  | DAdd s' X' (vp', vl') =>
      exists le' m', S = State fmain Sskip k e le' m' /\ RELCx X' (hadd s' (np, nl, vp', vl')) le' m'
  | DOut HUnsup _ _ => True
  | DOut L s' X' => exists le' m', atl (hlbl_id L) S le' m' /\ RELCx X' s' le' m'
  end.

Hypothesis Hst29 : Int.eq h_state (Int.repr 29) = false.
Hypothesis Hr64 : iand rules 64 = false.

Lemma chain_ok s c c26 ht le m k np nl vp vl :
  call_cont k = kc ->
  lxok c -> l_n c = [(Mptr, Vptr bb (Ptrofs.repr (so + np))); (Mint64, Vlong (Int64.repr nl))] ->
  l_v c = [(Mptr, Vptr bb (Ptrofs.repr (so + vp))); (Mint64, Vlong (Int64.repr vl))] ->
  vok x np nl -> vok x vp vl ->
  0 <= hhc s < Int.unsigned hnum -> -1 <= hidx s < hhc s -> Z.of_nat (length (hl s)) = hhc s ->
  (forall i np' nl' hp hln, nth_error (hl s) i = Some (np', nl', hp, hln) -> vok x hp hln) ->
  temps le (TLH s) -> minv m0 fpw (RPHx x s c26 ht ++ EXT bf c ++ g2_regions ++ Rx) m ->
  length (cmv c26) = 16%nat -> Z.of_nat (length ht) = 32 * (Int.unsigned hnum - hhc s) ->
  reaches (State fmain dw_r3 (Kloop1 dw_body Sbreak k) e le m) (CPOST k np nl (hchain cc rules h_state x s np nl vp vl)).
Proof.
  intros Hkk Hlx En Ev (Hv1 & Hv2 & Hv3) (Hv4 & Hv5 & Hv6) Hhc Hidx Hlen Hhv HL Hm Hc26 Hht.
  destruct c as [cn cv cbl c13 c14 c15 c16 c17 c18 c19 c20 c21].
  destruct Hlx as (Ln & Lv & Lbl & L13 & L14 & L15 & L16 & L17 & L18 & L19 & L20 & L21).
  cbn [l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21] in *. subst cn cv. destruct Lbl as [vbl ->].
  pose proof (Hfr_x _n ltac:(simpl; tauto)) as Hfr_n. pose proof (Hfr_x _v ltac:(simpl; tauto)) as Hfr_v.
  pose proof (Hfr_x _body_len ltac:(simpl; tauto)) as Hfr_bl.
  pose proof (Hfr_x __res__13 ltac:(simpl; tauto)) as Hfr13. pose proof (Hfr_x __res__14 ltac:(simpl; tauto)) as Hfr14.
  pose proof (Hfr_x __res__15 ltac:(simpl; tauto)) as Hfr15. pose proof (Hfr_x __res__16 ltac:(simpl; tauto)) as Hfr16.
  pose proof (Hfr_x __res__17 ltac:(simpl; tauto)) as Hfr17.
  unfold HdBase.TLH in HL; unfold HdBase.RPH, EXT, g2_regions in Hm; cbn [app lit_regions map km_tab lits2 l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21] in Hm.
  pose proof Hbuf as [?Hb1 ?Hb2]. pose proof Hom as (?Ho1 & ?Ho2 & ?Ho3). unfold nb in *.
  unfold dw_r3.
  assert (Hr64' : Int.eq (Int.and rules (Int.repr 64)) Int.zero = true) by (unfold iand in Hr64; apply negb_false_iff in Hr64; exact Hr64).
  repeat (first [step | hcall | call_ist2g | call_isteqi | call_te | call_cl | call_conn | call_upg | call_auth | call_sethdr | split_ifd2]).
  all: lazymatch goal with |- reaches (State _ (Scall _ (Evar _isteqi _) [Evar _v _; Efield _ _ _]) _ _ _ _) _ =>
    lazymatch goal with Hq : Int.eq (Int.repr (hidx ?sv)) (Int.neg (Int.repr 1)) = false |- _ =>
      assert (Hi0 : 0 <= hidx s)
        by (destruct (Z.eq_dec (hidx sv) (-1)) as [E|E]; [rewrite E in Hq; vm_compute in Hq; discriminate Hq | lia]);
      destruct (nth_error (hl sv) (Z.to_nat (hidx sv))) as [[[[np' nl'] hp] hln]|] eqn:Enth;
      [ pose proof (Hhv _ _ _ _ _ Enth) as (Hw1 & Hw2 & Hw3); call_isteqi_host
      | exfalso; apply nth_error_None in Enth; lia ] end | _ => idtac end.
  all: repeat (first [step | hcall | split_ifd2]).
  all: unfold CPOST, hchain; cbv zeta; rewrite ?Hst29, ?Hr64; cbn [negb andb orb].
  all: repeat match goal with H : ?a = ?b |- context [?a] =>
         lazymatch b with true => rewrite H | false => rewrite H | (_, _) => rewrite H end end; cbn [negb andb orb fst snd].
  all: unfold iand; repeat match goal with H : ?a = ?b |- context [?a] =>
         lazymatch b with true => rewrite H | false => rewrite H | (_, _) => rewrite H end end; cbn [negb andb orb fst snd].
  all: try (match goal with H : Int.eq (Int.repr (hidx ?s0)) (Int.neg (Int.repr 1)) = ?b |- _ =>
         let E := fresh "Ehi" in assert (E : (hidx s0 =? -1) = b) by (apply int_eq_m1; [pose proof (Int.unsigned_range hnum); lia | exact H]);
         rewrite E end).
  all: try (match goal with H : nth_error ?l ?i = Some _ |- context [nth ?i ?l ?d] => erewrite (@nth_error_nth _ l i _ d H) end).
  all: try unfold hharden; repeat match goal with H : ?a = ?b |- context [?a] =>
         lazymatch b with true => rewrite H | false => rewrite H | (_, _) => rewrite H end end; cbn [negb andb orb fst snd].
  all: repeat match goal with H : ?a = ?b |- context [?a] =>
         lazymatch b with true => rewrite H | false => rewrite H | (_, _) => rewrite H end end; cbn [negb andb orb fst snd].
  all: fin_exit.
Qed.

End HCH.

Section HC.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int).
Variables (hb : block) (ho : Z).
Variable rules : int.
Variables (sk : Z) (sl0 : sls).
Variable cc : ccs.
Variable Rx : list massert.
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hbuf : 0 <= so /\ so + nb x < Ptrofs.modulus.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
Hypothesis Hfp_hdng : forall o, 0 <= o < 12 -> fpw b_hdng o.
Hypothesis Hfp_buf : forall o, so <= o < so + nb x -> fpw bb o.
Hypothesis Hfp_hdr : forall o, ho <= o < ho + 32 * Int.unsigned hnum -> fpw hb o.
Hypothesis Hhb : Mem.valid_block m0 hb.
Hypothesis Hho : (8 | ho).
Hypothesis Hhob : 0 <= ho /\ ho + 32 * Int.unsigned hnum < Ptrofs.modulus.
Hypothesis Hhn : Int.unsigned hnum <= Int.max_signed.
Hypothesis Hxlen : nb x <= Int.max_signed.
Hypothesis Hfr_sl : ~ Mem.valid_block m0 (bf _sl).
Hypothesis Hfr_26 : ~ Mem.valid_block m0 (bf __res__26).
Hypothesis Hpbuf : perm_order pbuf Writable.
Hypothesis Hfr_x : forall id, In id [_n; _v; _body_len; __res__13; __res__14; __res__15; __res__16; __res__17;
                                    __res__18; __res__19; __res__20; __res__21] -> ~ Mem.valid_block m0 (bf id).
Hypothesis Hte : te_ok cc.
Hypothesis Hcl : cl_ok cc.
Hypothesis Hconn : conn_ok cc.
Hypothesis Hupg : upg_ok cc.
Hypothesis Hauth : auth_ok cc.

Local Notation e := (env_of bf).
Local Notation RELHx R X := (HdBase.RELH bf m0 fpw R bb so X pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0).
Local Notation atl := (HdBase.atl kc bf).
Local Notation TLH := (HdBase.TLH bb so x vslp hnum bm om hb ho sk).
Local Notation RPHx X := (HdBase.RPH bf bb so X pbuf bm om h_state h_next h_ec h_es hb ho rules sl0).
Local Notation WFH := (HdBase.WFH x hnum sk).



Definition RELC (X : list byte) (s : hs) (le : temp_env) (m : mem) : Prop :=
  exists c, lxok c /\ RELHx (EXT bf c ++ g2_regions ++ Rx) X s le m.

(** What [complete_header] needs of the machine state. *)
Definition WFC (s : hs) : Prop :=
  WFH s /\ 0 <= hsol s <= hcol s /\ hcol s <= hsov s <= heol s /\ 1 <= heol s /\ sk + heol s <= hpi s.

Definition POSTC (r : hlbl * hs * list byte) (S : state) : Prop :=
  match r with
  | (HUnsup, _, _) => True
  | (L', s', X') => length X' = length x /\ exists le' m', atl (hlbl_id L') S le' m' /\ RELC X' s' le' m'
  end.

Lemma step_complete s S le m :
  atl (hlbl_id Complete) S le m -> WFC s -> RELC x s le m ->
  reaches S (POSTC (hcomplete cc sk rules h_state hnum x s)).
Proof.
  intros Hat (Hw & Hc1 & Hc2 & Hc3 & Hc4) (c & Hlx & HL & c26 & ht & Hm & Hc26 & Hht).
  destruct c as [cn cv cbl c13 c14 c15 c16 c17 c18 c19 c20 c21].
  destruct Hlx as (Ln & Lv & Lbl & L13 & L14 & L15 & L16 & L17 & L18 & L19 & L20 & L21). cbn [l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21] in *.
  destruct Lbl as [vbl ->].
  eapply reaches_atl; [exact Hat|]; clear Hat; at_label.
  pose proof (Hfr_x _n ltac:(simpl; tauto)) as Hfr_n. pose proof (Hfr_x _v ltac:(simpl; tauto)) as Hfr_v.
  pose proof (Hfr_x _body_len ltac:(simpl; tauto)) as Hfr_bl.
  pose proof (Hfr_x __res__13 ltac:(simpl; tauto)) as Hfr13. pose proof (Hfr_x __res__14 ltac:(simpl; tauto)) as Hfr14.
  pose proof (Hfr_x __res__15 ltac:(simpl; tauto)) as Hfr15. pose proof (Hfr_x __res__16 ltac:(simpl; tauto)) as Hfr16.
  pose proof (Hfr_x __res__17 ltac:(simpl; tauto)) as Hfr17. pose proof (Hfr_x __res__18 ltac:(simpl; tauto)) as Hfr18.
  pose proof (Hfr_x __res__19 ltac:(simpl; tauto)) as Hfr19. pose proof (Hfr_x __res__20 ltac:(simpl; tauto)) as Hfr20.
  pose proof (Hfr_x __res__21 ltac:(simpl; tauto)) as Hfr21.
  unfold TLH in HL; unfold HdBase.RPH, EXT, g2_regions in Hm; cbn [app lit_regions map km_tab lits2 l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21] in Hm.
  destruct Hw as (?Hw1 & ?Hw2 & ?Hw3 & ?Hw4 & ?Hw5 & ?Hw6 & ?Hw7 & ?Hw8 & ?Hw9).
  pose proof Hbuf as [?Hb1 ?Hb2]. pose proof Hom as (?Ho1 & ?Ho2 & ?Ho3). unfold nb in *.
  unfold hcomplete.
  hrun_nl.
  set (sov := trim1 sk x (Z.to_nat (heol s - hsov s)) (hsov s) (heol s)).
  pose proof (trim1_range sk x (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia)) as Hsov. fold sov in Hsov.
  eapply (trim1_loop bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0 Hbuf Hom Hxlen _ s c26 ht _ _ _ _ _ (hsov s));
    [reflexivity | lia | lia | unfold nb; lia | cbn [hpi hsol hcol hsov heol hhc hst hidx hset_sov]; stemps
    | unfold HdBase.RPH; cbn [app lit_regions map km_tab]; exact Hm | ].
  fold sov. intros le1 HL1. clear HL.
  hrun_nl.
  set (eol := trim2 sk x (Z.to_nat (heol s - sov)) (heol s) sov).
  pose proof (trim2_range sk x (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia)) as Heol. fold eol in Heol.
  eapply (trim2_loop bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0 Hbuf Hom Hxlen _ (hset_sov s sov) c26 ht _ _ _ _ _ (heol s));
    [reflexivity | cbn [hsov hset_sov]; lia | lia | lia | unfold nb; lia
    | cbn [hpi hsol hcol hsov heol hhc hst hidx hset_sov hset_eol] in HL1 |- *; stemps
    | unfold HdBase.RPH; cbn [app lit_regions map km_tab hflags hcl hbl hfound hfixed hl hset_sov]; exact Hm | ].
  cbn [hsov hset_sov]. fold eol. intros le2 HL2. clear HL1.
  unfold HdBase.TLH in HL2; cbn [hpi hsol hcol hsov heol hhc hst hidx hset_sov hset_eol] in HL2.
  hrun_nl. call_ist2g. hrun_nl. call_ist2g. hrun_nl.
  Show 1.
Abort.

End HC.
