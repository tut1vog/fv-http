(** * [http_msg_last_lf]: the locals, and the tactics for the calls it makes *)
From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach MachH Lbl RqBase HdBase MachC HdCBase SetHdr Find HdC HdC2 UriM UriFn UriFn2 MachL LastBase.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

(** The locals that [last_lf] uses, with any contents. *)
Record ly := mkLy { y_parser : list cell; y_scheme : list cell; y_auth : list cell; y_host : list cell;
  y_uhost : list cell; y_uport : list cell; y_nhost : list cell; y_port : list cell;
  y_1 : list cell; y_2 : list cell; y_3 : list cell; y_4 : list cell; y_5 : list cell; y_6 : list cell;
  y_7 : list cell; y_8 : list cell; y_9 : list cell; y_10 : list cell; y_11 : list cell; y_12 : list cell }.

Definition LY (bf : ident -> block) (c : ly) : list massert :=
  [mb Freeable (bf _parser) 0 (cmv (y_parser c)); mb Freeable (bf _scheme) 0 (cmv (y_scheme c));
   mb Freeable (bf _authority) 0 (cmv (y_auth c)); mb Freeable (bf _host__1) 0 (cmv (y_host c));
   mb Freeable (bf _uri_host) 0 (cmv (y_uhost c)); mb Freeable (bf _uri_port) 0 (cmv (y_uport c));
   mb Freeable (bf _new_host) 0 (cmv (y_nhost c)); mb Freeable (bf _port) 0 (cmv (y_port c));
   mb Freeable (bf __res__1) 0 (cmv (y_1 c)); mb Freeable (bf __res__2) 0 (cmv (y_2 c));
   mb Freeable (bf __res__3) 0 (cmv (y_3 c)); mb Freeable (bf __res__4) 0 (cmv (y_4 c));
   mb Freeable (bf __res__5) 0 (cmv (y_5 c)); mb Freeable (bf __res__6) 0 (cmv (y_6 c));
   mb Freeable (bf __res__7) 0 (cmv (y_7 c)); mb Freeable (bf __res__8) 0 (cmv (y_8 c));
   mb Freeable (bf __res__9) 0 (cmv (y_9 c)); mb Freeable (bf __res__10) 0 (cmv (y_10 c));
   mb Freeable (bf __res__11) 0 (cmv (y_11 c)); mb Freeable (bf __res__12) 0 (cmv (y_12 c))].

Definition lyok (c : ly) : Prop :=
  length (cmv (y_parser c)) = 24%nat /\ length (cmv (y_scheme c)) = 16%nat /\ length (cmv (y_auth c)) = 16%nat /\
  length (cmv (y_host c)) = 16%nat /\ length (cmv (y_uhost c)) = 16%nat /\ length (cmv (y_uport c)) = 16%nat /\
  length (cmv (y_nhost c)) = 16%nat /\ length (cmv (y_port c)) = 16%nat /\
  length (cmv (y_1 c)) = 16%nat /\ length (cmv (y_2 c)) = 16%nat /\ length (cmv (y_3 c)) = 16%nat /\
  length (cmv (y_4 c)) = 16%nat /\ length (cmv (y_5 c)) = 16%nat /\ length (cmv (y_6 c)) = 16%nat /\
  length (cmv (y_7 c)) = 16%nat /\ length (cmv (y_8 c)) = 16%nat /\ length (cmv (y_9 c)) = 16%nat /\
  length (cmv (y_10 c)) = 24%nat /\ length (cmv (y_11 c)) = 16%nat /\ length (cmv (y_12 c)) = 16%nat.

Definition lf_k (kc : cont) : cont :=
  match find_label _http_msg_last_lf (fn_body fmain) kc with Some (_, Kseq _ k) => k | _ => Kstop end.


Lemma ltu_z a n : 0 <= a <= Int.max_unsigned -> Int.ltu (Int.repr a) n = (a <? Int.unsigned n).
Proof.
  intros H. unfold Int.ltu. rewrite Int.unsigned_repr by lia.
  destruct (zlt a (Int.unsigned n)), (Z.ltb_spec a (Int.unsigned n)); auto; lia.
Qed.

Ltac ltu_norm :=
  match goal with
  | H : negb (Int.ltu (Int.repr ?a) ?n) = false |- _ =>
      rewrite (ltu_z a n) in H by (pose proof (Int.unsigned_range_2 n); rng); apply negb_eq_false, Z.ltb_lt in H
  | H : negb (Int.ltu (Int.repr ?a) ?n) = true |- _ =>
      rewrite (ltu_z a n) in H by (pose proof (Int.unsigned_range_2 n); rng); apply negb_eq_true, Z.ltb_ge in H
  | H : Int.ltu (Int.repr ?a) ?n = true |- _ =>
      rewrite (ltu_z a n) in H by (pose proof (Int.unsigned_range_2 n); rng); apply Z.ltb_lt in H
  | H : Int.ltu (Int.repr ?a) ?n = false |- _ =>
      rewrite (ltu_z a n) in H by (pose proof (Int.unsigned_range_2 n); rng); apply Z.ltb_ge in H
  end.

Ltac call_sethdr_g :=
  lazymatch goal with Hm : minv ?m0 ?fpw ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall None (Evar _http_set_hdr _) [Ebinop Oadd _ ?ei _; Evar ?nid _; Evar ?vid _]) _ (env_of ?bf) ?le ?mm) _ =>
  unfold istc in Hm;
  lazymatch type of Hm with context [mb Writable ?hb ?ho (cmv ?pre ++ ?ht)] =>
  lazymatch type of Hm with context [mb ?pn (bf nid) 0 (cmv [(Mptr, Vptr ?nb ?no); (Mint64, Vlong ?nl)])] =>
  lazymatch type of Hm with context [mb ?pv (bf vid) 0 (cmv [(Mptr, Vptr ?vb ?vo); (Mint64, Vlong ?vl)])] =>
  lazymatch type of Hm with minv _ _ ?R2 _ =>
  let W := constr:([mb Writable hb ho (cmv pre ++ ht); mb pn (bf nid) 0 (cmv [(Mptr, Vptr nb no); (Mint64, Vlong nl)]);
                    mb pv (bf vid) 0 (cmv [(Mptr, Vptr vb vo); (Mint64, Vlong vl)])]) in
  let F := rm_all W R2 in
  let Hp := fresh "Hp" in
  assert (Hp : Permutation R2 (W ++ F)) by (cbn [app]; perm_solve);
  apply (minv_perm _ _ _ _ _ Hp) in Hm; clear Hp; cbn [app] in Hm;
  eapply (sethdr_gen bf m0 fpw hb ho _ le L mm F _ pre ht _ ei nid vid pn pv nb no nl vb vo vl HL);
  [ solve_assoc | intros; ev | reflexivity
  | rewrite ?cmv_app, ?length_app, ?hdrs_len; cbn [length]; lia
  | lazymatch goal with Hhn : Int.unsigned ?hn <= Int.max_signed |- _ => pose proof (Int.unsigned_range_2 hn) end; lia
  | assumption | assumption
  | lazymatch goal with Hfx : forall id, In id _ -> ~ Mem.valid_block _ _ |- _ => apply Hfx; simpl; tauto end
  | lazymatch goal with Hfx : forall id, In id _ -> ~ Mem.valid_block _ _ |- _ => apply Hfx; simpl; tauto end
  | reflexivity | reflexivity
  | let o := fresh "o" in let Ho := fresh "Ho" in intros o Ho;
    lazymatch goal with Hfp : forall o, ho <= o < _ -> _ hb o |- _ => apply Hfp end;
    rewrite ?length_app, ?cmv_app, ?length_app, ?hdrs_len in Ho; lia
  | lia
  | exact Hm
  | let le' := fresh "le" in let m' := fresh "m" in let HL' := fresh "HL" in let Hm' := fresh "Hm" in
    intros le' m' HL' Hm'; clear HL Hm ]
  end end end end end.




Lemma sch_span_ge X f i e : i <= sch_span X f i e.
Proof.
  revert i. induction f as [|f IH]; intros i; cbn [sch_span]; [lia|].
  destruct (_ && _); [specialize (IH (i + 1)); lia | lia].
Qed.

Lemma scheme_m_range X u n sa sn : scheme_m X u n = Some (sa, sn) -> sa = u /\ 0 < sn <= n.
Proof.
  unfold scheme_m. destruct (isalpha_z _); [|discriminate].
  pose proof (sch_span_ge X (Z.to_nat n) (u + 1) (u + n)).
  destruct (_ && _ && _ && _ && _ && _) eqn:E; [|discriminate].
  intros Hs; inversion Hs; subst.
  repeat (apply andb_prop in E as [E ?]). apply Z.ltb_lt in E.
  repeat match goal with H : (_ <? _) = true |- _ => apply Z.ltb_lt in H end. lia.
Qed.


Lemma auth_scan_range X f i e st sa pa :
  st <= i -> i <= e -> auth_scan X f i e st = (sa, pa) -> st <= sa <= pa /\ i <= pa <= e.
Proof.
  revert i st. induction f as [|f IH]; intros i st H1 H2 E; cbn [auth_scan] in E; [inversion E; subst; lia|].
  destruct ((i <? e) && _) eqn:C; [|inversion E; subst; lia].
  apply andb_prop in C as [C _]. apply Z.ltb_lt in C.
  apply IH in E; [| destruct (ub X i =? 64); lia | lia]. destruct (ub X i =? 64); lia.
Qed.

Ltac fp_tac ::= repeat (apply fp_eqv_cons; [apply fp_mb; first [reflexivity
  | repeat (match goal with H : length (cmv ?c) = _ |- context [length (cmv ?c)] => rewrite H end); reflexivity
  | rewrite !length_map; first [reflexivity | unfold rplc; rewrite !length_app, length_firstn, length_skipn; lia]] |]); apply fp_eqv_nil.



Ltac post_w2 Hm Hs Hu :=
  lazymatch type of Hm with minv _ _ ?R _ =>
  lazymatch type of Hu with Mem.unchanged_on (fun b o => ~ m_footprint (seps ?W) b o) ?m1 ?m2 =>
  let WR := pick_regions W R in
  change (Mem.unchanged_on (fun b o => ~ m_footprint (seps WR) b o) m1 m2) in Hu;
  post_w Hm Hs Hu end end.

Ltac split_sl Hm :=
  cbn [app] in Hm;
  lazymatch type of Hm with minv _ _ ?R _ =>
    let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
    let i := find_mb R constr:(bf _sl) O in
    lazymatch i with (?n, ?A) =>
    let F := eval cbn [rm_nth] in (rm_nth n R) in
    apply (minv_perm _ _ _ (A :: F)) in Hm; [|perm_solve] end end;
  lazymatch type of Hm with minv _ _ (mb ?p ?b 0 (cmv (?a :: ?b' :: ?c :: ?d :: ?rest)) :: _) _ =>
    change (cmv (a :: b' :: c :: d :: rest)) with (cmv ([a; b'] ++ [c; d] ++ rest)) in Hm end;
  rewrite !cmv_app in Hm; apply minv_split3 in Hm;
  repeat match type of Hm with context [?a + Z.of_nat (length (cmv ?c))] =>
    let z := eval vm_compute in (a + Z.of_nat (length (cmv c))) in replace (a + Z.of_nat (length (cmv c))) with z in Hm by reflexivity end.

Ltac call_upi :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ (Evar _http_uri_parser_init _) [Eaddrof (Evar ?rid _) _; _]) _ (env_of ?bf) ?le ?mm) _ =>
  lazymatch R with context [mb ?pr (bf rid) 0 (cmv ?cr)] =>
  lazymatch R with context [mb ?pu (bf _sl) 0 (cmv (_ :: _ :: (Mptr, Vptr ?sb (Ptrofs.repr (?bo + ?u))) :: (Mint64, Vlong (Int64.repr ?n)) :: _))] =>
  lazymatch R with context [mb ?q sb bo (map Byte ?X)] =>
  let kk := cgoal tt in
  eapply r_call_spec with (fd := Internal f_http_uri_parser_init);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form2; eapply (uri_parser_init_spec kk mm pr (bf rid) 0 cr pu (bf _sl) 16 q sb bo X u n);
    [ idtac "U0"; exact I | solve_perm | assumption | exists 0; reflexivity | exists 2; reflexivity
    | lia | lia | assumption | (split; [lia | split; lia]) | lia
    | change (istc sb (bo + u) n) with [(Mptr, Vptr sb (Ptrofs.repr (bo + u))); (Mint64, Vlong (Int64.repr n))];
      let Hm2 := fresh "Hm2" in pose proof Hm as Hm2; idtac "U1"; split_sl Hm2; idtac "U2"; pre_seps Hm2 ]
  | let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
    let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [Hs Hu] le' HL'; cbn [opt_upd] in HL'; clear HL;
    unfold parser_c in Hs; post_w2 Hm Hs Hu ]
  end end end end.


Ltac call_istlen_sl :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _istlen _) [Efield (Efield (Evar _sl _) _rq _) _u _]) _ (env_of ?bf) ?le ?mm) _ =>
  lazymatch R with context [mb ?pu (bf _sl) 0 (cmv (_ :: _ :: (Mptr, ?vp) :: (Mint64, Vlong ?ln) :: _))] =>
  idtac "I0"; eapply r_call_spec with (fd := Internal f_istlen);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; eapply (istlen_spec _ mm (bf _sl) 16 pu vp ln);
    [ idtac "I1"; exact I | idtac "I2"; let Hm2 := fresh "Hm2" in pose proof Hm as Hm2; split_sl Hm2;
                lazymatch type of Hm2 with minv _ _ ?R2 _ =>
                  let i := find_mb R2 constr:(bf _sl) O in lazymatch i with (?n, _) =>
                  exact (seps_nth _ _ (S n) _ (minv_seps _ _ _ _ Hm2) eq_refl) end end
    | idtac "I3"; exists 2; reflexivity | exact I ]
  | idtac "I4"; let v := fresh "v" in let m' := fresh "m" in let Hu := fresh "Hu" in let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [-> Hu] le' HL'; cbn [opt_upd] in HL'; norm_temps HL';
    let Hm' := fresh "Hm" in pose proof (minv_ro _ _ _ _ _ Hm Hu) as Hm'; clear Hm Hu HL ]
  end end.

Ltac call_pscheme :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ (Evar _http_parse_scheme _) [Eaddrof (Evar ?rid _) _; Eaddrof (Evar ?pid _) _]) _ (env_of ?bf) ?le ?mm) _ =>
  lazymatch R with context [mb ?pr (bf rid) 0 (cmv ?cr)] =>
  lazymatch R with context [mb ?pp (bf pid) 0 (cmv [(Mptr, Vptr ?sb (Ptrofs.repr (?bo + ?u))); (Mint64, Vlong (Int64.repr ?n));
                                                      (Mint32, Vint (Int.repr 0)); (Mint32, Vint (Int.repr 3))])] =>
  lazymatch R with context [mb ?q sb bo (map Byte ?X)] =>
  let kk := cgoal tt in
  eapply r_call_spec with (fd := Internal f_http_parse_scheme);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form2; eapply (parse_scheme_spec kk mm pr (bf rid) 0 cr pp (bf pid) 0 q sb bo X u n);
    [ exact I | solve_perm | solve_perm | assumption | exists 0; reflexivity | exists 0; reflexivity
    | lia | lia | (split; [lia | split; lia]) | lia
    | unfold parser_c; pre_pick Hm ]
  | let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
    let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [Hs Hu] le' HL'; cbn [opt_upd] in HL'; clear HL;
    let sa := fresh "sa" in let sn := fresh "sn" in let Es := fresh "Esch" in
    destruct (scheme_m X u n) as [[sa sn]|] eqn:Es; [pose proof (scheme_m_range X u n sa sn Es) as [? ?]; subst sa|]; cbn [sch_after isto] in Hs; unfold parser_c, istc, null_ist in Hs, Hu;
    post_w2 Hm Hs Hu ]
  end end end end.

Ltac call_pauth :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ (Evar _http_parse_authority _) [Eaddrof (Evar ?rid _) _; Eaddrof (Evar ?pid _) _; _]) _ (env_of ?bf) ?le ?mm) _ =>
  lazymatch R with context [mb ?pr (bf rid) 0 (cmv ?cr)] =>
  lazymatch R with context [mb ?pp (bf pid) 0 (cmv [(Mptr, Vptr ?sb (Ptrofs.repr ?z)); (Mint64, Vlong (Int64.repr ?n));
                                                      (Mint32, Vint (Int.repr 1)); (Mint32, Vint (Int.repr 3))])] =>
  lazymatch R with context [mb ?q sb ?bo (map Byte ?X)] =>
  let u := off_of z bo in
  let kk := cgoal tt in
  eapply r_call_spec with (fd := Internal f_http_parse_authority);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form2; eapply (parse_authority_spec kk mm pr (bf rid) 0 cr pp (bf pid) 0 q sb bo X u n);
    [ exact I | solve_perm | solve_perm | assumption | exists 0; reflexivity | exists 0; reflexivity
    | lia | lia | assumption | (split; [lia | split; lia])
    | unfold parser_c; pre_pick Hm ]
  | let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
    let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [Hs Hu] le' HL'; cbn [opt_upd] in HL'; clear HL;
    let aa := fresh "aa" in let ap := fresh "ap" in let Ea := fresh "Eas" in
    destruct (auth_scan X (Z.to_nat n) u (u + n) u) as [aa ap] eqn:Ea;
    pose proof (auth_scan_range X (Z.to_nat n) u (u + n) u aa ap ltac:(lia) ltac:(lia) Ea); unfold parser_c, istc in Hs, Hu;
    post_w2 Hm Hs Hu ]
  end end end end.


Ltac call_auth_g :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _http_authority_has_forbidden_char _) [Evar ?aid _]) _ (env_of ?bf) ?le ?mm) _ =>
  lazymatch goal with Hau : auth_ok ?cc |- _ =>
  lazymatch R with context [mb ?pv (bf aid) 0 (cmv [(Mptr, Vptr ?bs (Ptrofs.repr ?vo)); (Mint64, Vlong (Int64.repr ?l))])] =>
  lazymatch R with context [mb ?q bs ?bo (map Byte ?X)] =>
  let a := off_of vo bo in
  let kk := cgoal tt in
  let Hc := fresh "Hc" in
  assert (Hc := Hau kk mm pv (bf aid) 0 bs bo q X a l I ltac:(exists 0; reflexivity)
                ltac:(split; [lia|split; lia]) ltac:(unfold RO, g2_regions; cbn [app map lits2]; unfold istc; pre_pick Hm));
  eapply r_call_spec with (fd := Internal f_http_authority_has_forbidden_char);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; exact Hc | clear Hc; fin_call Hm; let E := fresh "Eau" in destruct (auth_c cc (sub X a l)) eqn:E ]
  end end end end.



Ltac env_blk en id ::=
  lazymatch en with
  | env_of ?bf => constr:(bf id)
  | _ => eval cbv in (match en ! id with Some (b, _) => b | None => xH end)
  end.

Ltac call_ghp2 :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ (Evar _http_get_host_port _) [Eaddrof (Evar ?rid _) _; ?arg]) _ ?en ?le ?mm) _ =>
  let br := env_blk en rid in
  let ba := arg_blk en L arg in idtac "G1" br ba;
  lazymatch R with context [mb ?pr br 0 (cmv ?cr)] =>
  lazymatch R with context [mb ?pa ba ?oa (cmv ?ca)] =>
  lazymatch ca with [(Mptr, Vptr ?sb (Ptrofs.repr ?so)); (Mint64, Vlong (Int64.repr ?n))] =>
  lazymatch R with context [mb ?q sb ?bo (map Byte ?X)] =>
  let a := off_of so bo in
  let kk := cgoal tt in
  eapply r_call_spec with (fd := Internal f_http_get_host_port);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form2; eapply (get_host_port_spec kk mm pr br 0 cr pa ba oa q sb bo X a n);
    [ exact I | solve_perm | first [reflexivity | assumption] | exists 0; reflexivity | first [exists 0; reflexivity | assumption]
    | lia | lia | lia | (split; [lia | split; lia])
    | change (istc sb (bo + a) n) with ca; pre_pick Hm ]
  | let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
    let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [Hs Hu] le' HL'; cbn [opt_upd] in HL'; clear HL;
    let pp := fresh "pp" in let pl := fresh "pl" in let Ep := fresh "Ep" in
    destruct (port_m X a n) as [[pp pl]|] eqn:Ep;
    [ pose proof (port_m_range X a n pp pl ltac:(lia) Ep); cbn [isto] in Hs; unfold istc in Hs
    | cbn [isto] in Hs; unfold null_ist in Hs ];
    post_w2 Hm Hs Hu ]
  end end end end end.

Ltac call_dp2 :=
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


Ltac castt ::= vnorm_hook; csimpl;
  first [ reflexivity
        | lazymatch goal with |- context [Mem.weak_valid_pointer ?m ?b ?o] =>
            let W := fresh "W" in assert (W : Mem.weak_valid_pointer m b o = true) by
              (let F := fresh "HF" in mb_fact m b F; eapply (mb_weak_valid m _ b _ _ _ F);
               [ solve_perm
               | rewrite ?Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia); lia
               | rewrite ?cmv_app, ?length_app, ?cmv_length; cbv [fold_right fst size_chunk_nat size_chunk Mptr Archi.ptr64]; simpl; lia ]);
            rewrite W; clear W; reflexivity end ].

Ltac lcall :=
  lazymatch goal with |- reaches (State _ (Scall _ (Evar ?fid _) _) _ _ _ _) _ =>
    lazymatch fid with
    | _http_get_host_port => call_ghp2
    | _http_is_default_port => call_dp2
    | _isteqi => call_isteq_env
    | _istlen => call_acc f_istlen istlen_spec
    | _isttest => call_isttest
    end end.

Ltac at_tail := lazymatch goal with |- reaches (State _ (Ssequence (Sset _state (Econst_int (Int.repr 27) _)) _) _ _ _ _) _ => idtac end.


Ltac fmt_split :=
  lazymatch goal with |- reaches (State _ (Sswitch (Etempvar _t'180 _) _) _ _ _ _) _ =>
  lazymatch goal with H : temps _ ((_t'180, Vint (Int.repr (fmt_m ?X ?u ?n))) :: _) |- _ =>
    unfold fmt_m in *;
    let E := fresh "Ef" in
    destruct (n =? 0) eqn:E; [| destruct (ub X u =? 42) eqn:?Ef; [| destruct (ub X u =? 47) eqn:?Ef]];
    (cbn beta iota in *; eapply r_switch; [ev | reflexivity | ];
     lazymatch goal with |- context [select_switch ?z ?sl] =>
       let r := eval vm_compute in z in change z with r end;
     unfold select_switch; cbn [select_switch_case];
     repeat first [ rewrite zeq_true | rewrite zeq_false by discriminate ];
     cbn [select_switch_default seq_of_labeled_statement])
  end end.


Definition lf_add : statement := (Ssequence (Ssequence (Ssequence (Ssequence (Ssequence (Sifthenelse (Eunop Onotbool (Etempvar _ret__1 tint) tint) (Sset _t'148 (Ecast (Ebinop Oeq (Etempvar _host_idx tint) (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) tint) tbool)) (Sset _t'148 (Econst_int (Int.repr 0) tint))) (Sifthenelse (Etempvar _t'148 tint) (Ssequence (Scall (Some _t'150) (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil) tulong cc_default)) ((Evar _authority (Tstruct _ist noattr)) :: nil)) (Sset _t'149 (Ecast (Etempvar _t'150 tulong) tbool))) (Sset _t'149 (Econst_int (Int.repr 0) tint)))) (Sifthenelse (Etempvar _t'149 tint) (Sset _t'151 (Ecast (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) tbool)) (Sset _t'151 (Econst_int (Int.repr 0) tint)))) (Sifthenelse (Etempvar _t'151 tint) (Sset _t'152 (Ecast (Eunop Onotbool (Etempvar _skip_update tint) tint) tbool)) (Sset _t'152 (Econst_int (Int.repr 0) tint)))) (Sifthenelse (Etempvar _t'152 tint) (Sset _t'153 (Ecast (Eunop Onotbool (Etempvar _bad_authority tint) tint) tbool)) (Sset _t'153 (Econst_int (Int.repr 0) tint)))) (Sifthenelse (Etempvar _t'153 tint) (Ssequence (Sassign (Evar _new_host (Tstruct _ist noattr)) (Evar _authority (Tstruct _ist noattr))) (Ssequence (Ssequence (Scall None (Evar _http_get_host_port (Tfunction ((tptr (Tstruct _ist noattr)) :: (Tstruct _ist noattr) :: nil) tvoid {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|})) ((Eaddrof (Evar __res__2 (Tstruct _ist noattr)) (tptr (Tstruct _ist noattr))) :: (Evar _authority (Tstruct _ist noattr)) :: nil)) (Sassign (Evar _port (Tstruct _ist noattr)) (Evar __res__2 (Tstruct _ist noattr)))) (Ssequence (Sifthenelse (Ebinop Oge (Etempvar _hdr_count tuint) (Etempvar _hdr_num tuint) tint) (Ssequence (Sset _state (Econst_int (Int.repr 25) tint)) (Sgoto _http_output_full)) Sskip) (Ssequence (Ssequence (Ssequence (Scall (Some _t'145) (Evar _isttest (Tfunction ((Tstruct _ist noattr) :: nil) tint cc_default)) ((Evar _port (Tstruct _ist noattr)) :: nil)) (Sifthenelse (Etempvar _t'145 tint) (Ssequence (Scall (Some _t'147) (Evar _http_is_default_port (Tfunction ((Tstruct _ist noattr) :: (Tstruct _ist noattr) :: nil) tint cc_default)) ((Evar _scheme (Tstruct _ist noattr)) :: (Evar _port (Tstruct _ist noattr)) :: nil)) (Sset _t'146 (Ecast (Etempvar _t'147 tint) tbool))) (Sset _t'146 (Econst_int (Int.repr 0) tint)))) (Sifthenelse (Etempvar _t'146 tint) (Ssequence (Scall (Some _t'144) (Evar _istlen (Tfunction ((Tstruct _ist noattr) :: nil) tulong cc_default)) ((Evar _port (Tstruct _ist noattr)) :: nil)) (Ssequence (Sset _t'181 (Efield (Evar _new_host (Tstruct _ist noattr)) _len tulong)) (Sassign (Efield (Evar _new_host (Tstruct _ist noattr)) _len tulong) (Ebinop Osub (Etempvar _t'181 tulong) (Ebinop Oadd (Etempvar _t'144 tulong) (Econst_int (Int.repr 1) tint) tulong) tulong)))) Sskip)) (Ssequence (Sassign (Ederef (Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) (Etempvar _hdr_count tuint) (tptr (Tstruct _http_hdr noattr))) (Tstruct _http_hdr noattr)) (Ederef (Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) (Ebinop Osub (Etempvar _hdr_count tuint) (Econst_int (Int.repr 1) tint) tuint) (tptr (Tstruct _http_hdr noattr))) (Tstruct _http_hdr noattr))) (Ssequence (Ssequence (Scall None (Evar _ist2 (Tfunction ((tptr (Tstruct _ist noattr)) :: (tptr tvoid) :: tulong :: nil) tvoid {|cc_vararg:=None; cc_unproto:=false; cc_structret:=true|})) ((Eaddrof (Evar __res__1 (Tstruct _ist noattr)) (tptr (Tstruct _ist noattr))) :: (Evar ___stringlit_22 (tarray tschar 5)) :: (Ebinop Osub (Esizeof (tarray tschar 5) tulong) (Econst_int (Int.repr 1) tint) tulong) :: nil)) (Scall None (Evar _http_set_hdr (Tfunction ((tptr (Tstruct _http_hdr noattr)) :: (Tstruct _ist noattr) :: (Tstruct _ist noattr) :: nil) tvoid cc_default)) ((Ebinop Oadd (Etempvar _hdr (tptr (Tstruct _http_hdr noattr))) (Ebinop Osub (Etempvar _hdr_count tuint) (Econst_int (Int.repr 1) tint) tuint) (tptr (Tstruct _http_hdr noattr))) :: (Evar __res__1 (Tstruct _ist noattr)) :: (Evar _new_host (Tstruct _ist noattr)) :: nil))) (Sset _hdr_count (Ebinop Oadd (Etempvar _hdr_count tuint) (Econst_int (Int.repr 1) tint) tuint)))))))) Sskip)).

Ltac at_add := lazymatch goal with |- reaches (State _ (Ssequence (Ssequence (Ssequence (Ssequence (Ssequence (Sifthenelse (Eunop Onotbool (Etempvar _ret__1 _) _) _ _) _) _) _) _) _) _ _ _ _) _ => idtac end.

Ltac lrun := repeat (first [at_tail; fail 1 | at_add; fail 1 | progress ltu_norm | step | hcall | call_ist2g | call_sethdr_g | call_upi | call_istlen_sl | call_pscheme | call_pauth | call_auth_g | lcall | fmt_split | split_ifd]).
