(** * [http_msg_last_lf]: simulation of [MachL.lstep] *)
From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach MachH Lbl RqBase HdBase MachC HdCBase SetHdr Find HdC HdC2 UriM UriFn UriFn2 MachL Locs LastBase LastTac LastHost.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Section LF.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int).
Variables (hb : block) (ho : Z).
Variable rules : int.
Variables (sk : Z) (sl0 : sls).
Variable cc : ccs.
Variable Ry : list massert.
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hbuf : 0 <= so /\ so + nb x < Ptrofs.modulus.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
Hypothesis Hfp_hdng : forall o, 0 <= o < 12 -> fpw b_hdng o.
Hypothesis Hfp_hdr : forall o, ho <= o < ho + 32 * Int.unsigned hnum -> fpw hb o.
Hypothesis Hhb : Mem.valid_block m0 hb.
Hypothesis Hho : (8 | ho).
Hypothesis Hhob : 0 <= ho /\ ho + 32 * Int.unsigned hnum < Ptrofs.modulus.
Hypothesis Hhn : Int.unsigned hnum <= Int.max_signed.
Hypothesis Hxlen : nb x <= Int.max_signed.
Hypothesis Hx0 : (0 < length x)%nat.
Hypothesis Hfr_sl : ~ Mem.valid_block m0 (bf _sl).
Hypothesis Hfr_26 : ~ Mem.valid_block m0 (bf __res__26).
Hypothesis Hpbuf : perm_order pbuf Writable.
Hypothesis Hfr_x : forall id, In id [_n; _v; _body_len; __res__13; __res__14; __res__15; __res__16; __res__17;
                                    __res__18; __res__19; __res__20; __res__21;
                                    _parser; _scheme; _authority; _host__1; _uri_host; _uri_port; _new_host; _port;
                                    __res__1; __res__2; __res__3; __res__4; __res__5; __res__6; __res__7; __res__8;
                                    __res__9; __res__10; __res__11; __res__12] -> ~ Mem.valid_block m0 (bf id).
Hypothesis Hauth : auth_ok cc.
(** The request line: method found, URI inside the buffer. *)
Hypothesis Hmeth : exists mt, meth sl0 = Some mt /\ 0 <= mt <= 8.
Hypothesis Hup : 0 <= up sl0 /\ 0 <= ul sl0 /\ up sl0 + ul sl0 <= nb x /\ up sl0 < nb x.

Local Notation e := (env_of bf).
Local Notation atl := (HdBase.atl kc bf).
Local Notation TLH := (HdBase.TLH bb so x vslp hnum bm om hb ho sk).
Local Notation RPH := (HdBase.RPH bf bb so x pbuf bm om h_state h_next h_ec h_es hb ho rules sl0).
Local Notation WFH := (HdBase.WFH x hnum sk).
Local Notation POSTL := (POSTL kc bf m0 fpw bb so vslp bm om h_state h_next h_ec h_es hb ho sk sl0 Ry (mb pbuf bb so (map Byte x))).

Lemma tbl_term (l : list hdrent) np :
  tbl_c bb so sk (map EBuf l ++ [ETerm np]) =
  HdBase.hdrs_c bb so l ++ [(Mptr, Vptr bb (Ptrofs.repr (so + (sk + np)))); (Mint64, Vlong (Int64.repr 0));
                            (Mptr, Vptr 47%positive (Ptrofs.repr 0)); (Mint64, Vlong (Int64.repr 0))].
Proof.
  unfold tbl_c. rewrite flat_map_app. cbn [flat_map ent_c]. rewrite app_nil_r. f_equal.
  induction l as [|h l IH]; [reflexivity|]. cbn [map flat_map ent_c]. rewrite IH. reflexivity.
Qed.

Lemma and2052 f : Int.eq (Int.and f (Int.repr 2052)) Int.zero = true -> iand f 4 = false.
Proof.
  intros H. unfold iand. apply Int.same_if_eq in H.
  replace (Int.and f (Int.repr 4)) with (Int.and (Int.and f (Int.repr 2052)) (Int.repr 4))
    by (rewrite Int.and_assoc; reflexivity).
  rewrite H, Int.and_zero_l. reflexivity.
Qed.

Lemma tbl_host (l : list hdrent) vp vl np :
  tbl_c bb so sk (map EBuf l ++ [EHost vp vl; ETerm np]) =
  HdBase.hdrs_c bb so l ++ ([(Mptr, Vptr 26%positive (Ptrofs.repr 0)); (Mint64, Vlong (Int64.repr 4));
                             (Mptr, Vptr bb (Ptrofs.repr (so + vp))); (Mint64, Vlong (Int64.repr vl))] ++
                            [(Mptr, Vptr bb (Ptrofs.repr (so + (sk + np)))); (Mint64, Vlong (Int64.repr 0));
                             (Mptr, Vptr 47%positive (Ptrofs.repr 0)); (Mint64, Vlong (Int64.repr 0))]).
Proof.
  unfold tbl_c. rewrite flat_map_app. cbn [flat_map ent_c]. rewrite app_nil_r. f_equal.
  induction l as [|h l IH]; [reflexivity|]. cbn [map flat_map ent_c]. rewrite IH. reflexivity.
Qed.

Lemma reg_split3 p b o (P T : list cell) ht :
  mb p b o (cmv (P ++ T ++ T) ++ ht) = mb p b o (cmv P ++ (cmv T ++ cmv T ++ ht)).
Proof. rewrite !cmv_app, <- !app_assoc. reflexivity. Qed.

Lemma reg_join p b o (A T : list cell) ht :
  length (cmv T) = 32%nat ->
  mb p b o (cmv A ++ skipn 32 (cmv T ++ cmv T ++ ht)) = mb p b o (cmv (A ++ T) ++ ht).
Proof.
  intros H. rewrite skipn_app, H, Nat.sub_diag, skipn_O. rewrite skipn_all2 by lia.
  rewrite app_nil_l, cmv_app, <- app_assoc. reflexivity.
Qed.


Lemma tail_lf st k0 s tbl le m R ht :
  call_cont k0 = kc -> iand (hflags s) 4 = false -> temps le (TLX bb so vslp bm om sk s) ->
  minv m0 fpw (mb Freeable (bf _sl) 0 (cmv (slc bb so sl0)) ::
               mb Writable bm om (cmv (HdBase.h1cH h_state h_next h_ec h_es (hflags s) (hcl s) (hbl s))) ::
               mb Writable hb ho (cmv (tbl_c bb so sk tbl) ++ ht) ::
               mb Writable b_hdng 0 (cmv (hdng_c rules (hfound s) (hfixed s))) :: R ++ Ry) m ->
  locs bf R -> In (mb pbuf bb so (map Byte x)) R ->
  reaches (State fmain lf_tail (Kseq st k0) e le m) (POSTL k0 (ltail rules s tbl)).
Proof.
  intros Hk0 H4 HL Hm Hloc Hbf.
  eapply reaches_trans.
  - eapply (tail_ok kc bf m0 fpw bb so vslp bm om h_state h_next h_ec h_es hb ho rules sk sl0 Ry (mb pbuf bb so (map Byte x)) Hkc Hom Hfp_h1m Hfp_hdng);
      [cbn [call_cont]; exact Hk0 | exact H4 | exact HL | exact Hm | exact Hloc | exact Hbf].
  - intros S' HS. destruct (ltail rules s tbl) as [L s' | | st' s' tb]; cbn [POSTL] in HS |- *.
    + apply reaches_now. exact HS.
    + apply reaches_now. exact I.
    + destruct HS as (le' & m' & -> & HR). eapply reaches_step; [constructor|].
      apply reaches_now. exists le', m'. split; [reflexivity|exact HR].
Qed.



(** The Host header's entry, once [host_idx != -1] is known. *)
Ltac host_prep :=
  lazymatch goal with Hc : negb (Int.eq (Int.repr (hidx ?s)) (Int.neg (Int.repr 1))) = true, Hi : hidx ?s = -1 \/ _ |- _ =>
    let Ei := fresh "Ei" in
    destruct Hi as [Ei|Ei]; [exfalso; rewrite Ei in Hc; vm_compute in Hc; discriminate Hc|];
    let hnp := fresh "hnp" in let hnl := fresh "hnl" in let hhp := fresh "hhp" in let hhl := fresh "hhl" in let Enh := fresh "Enh" in
    destruct (nth_error (hl s) (Z.to_nat (hidx s))) as [[[[hnp hnl] hhp] hhl]|] eqn:Enh;
    [| exfalso; apply nth_error_None, inj_le in Enh; rewrite Z2Nat.id in Enh by lia; lia];
    let Eho := fresh "Eho" in
    assert (Eho : host_of s = Some (hhp, hhl)) by
      (unfold host_of; replace (hidx s =? -1) with false by (symmetry; apply Z.eqb_neq; lia);
       rewrite (nth_error_nth _ _ _ Enh); reflexivity);
    try rewrite Eho;
    let Hv := fresh "Hvh" in
    lazymatch goal with Hvk : forall i np nl hp hln, nth_error (hl s) i = Some _ -> vok _ _ _ |- _ =>
      pose proof (Hvk _ _ _ _ _ Enh) as Hv; pose proof Hv as (?Hvh1 & ?Hvh2 & ?Hvh3) end
  end.

Ltac host_copy :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L |- reaches (State _ (Sassign (Evar _host__1 _) _) ?k _ ?le ?mm) _ =>
  host_prep;
  lazymatch goal with Enh : nth_error (hl ?s) (Z.to_nat (hidx ?s)) = Some _ |- _ =>
  let ri := find_mb R hb O in let rj := find_mb R (bf _host__1) O in
  lazymatch ri with (?i, mb _ _ _ (cmv (HdBase.hdrs_c _ _ ?hl0 ++ ?T0) ++ ?ht0)) => lazymatch rj with (?j, mb _ _ _ ?Y) =>
  eapply (hostv_copy_t bf m0 fpw hb ho bb so k le L mm R i j hl0 T0 ht0 (hidx s) _ _ _ _ Y _ HL eq_refl eq_refl);
  [ lia | exact Enh | exact Hho | exact Hhb | assumption | exact Hm | reflexivity | reflexivity | assumption
  | let m' := fresh "m" in let Hm' := fresh "Hm" in intros m' Hm'; cbn [set_nth] in Hm'; unfold istc in Hm'; clear Hm ]
  end end end end.

Ltac call_vmis :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ (Evar _h1_validate_mismatch_authority _) [?a1; ?a2; ?a3]) _ ?en ?le ?mm) _ =>
  let b1 := arg_blk en L a1 in let b2 := arg_blk en L a2 in let b3 := arg_blk en L a3 in
  lazymatch R with context [mb ?p1 b1 ?o1 (cmv [(Mptr, Vptr ?sb (Ptrofs.repr ?s1)); (Mint64, Vlong (Int64.repr ?n1))])] =>
  lazymatch R with context [mb ?p2 b2 ?o2 (cmv [(Mptr, Vptr sb (Ptrofs.repr ?s2)); (Mint64, Vlong (Int64.repr ?n2))])] =>
  lazymatch R with context [mb ?p3 b3 ?o3 (cmv [(Mptr, Vptr sb (Ptrofs.repr ?s3)); (Mint64, Vlong (Int64.repr ?n3))])] =>
  lazymatch R with context [mb ?q sb ?bo (map Byte ?X)] =>
  let c1 := off_of s1 bo in let c2 := off_of s2 bo in let c3 := off_of s3 bo in
  call_ro f_h1_validate_mismatch_authority ltac:(idtac; eapply (vmis_spec _ mm p1 b1 o1 p2 b2 o2 p3 b3 o3 q sb bo X (Some (c1, n1)) c2 n2 c3 n3);
     [ exact I | first [exists 0; reflexivity | assumption] | first [exists 0; reflexivity | assumption] | first [exists 0; reflexivity | assumption]
     | lia | lia | lia | first [assumption | split; [lia | split; lia]] | first [assumption | split; [lia | split; lia]]
     | cbn; first [assumption | split; [lia | split; lia]]
     | cbn [isto]; unfold istc, g2_regions; cbn [app map lits2]; pre_pick Hm ])
  end end end end end.

Ltac call_vconn_null :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall _ (Evar _h1_validate_connect_authority _) [?a1; ?a2; Etempvar _host _]) _ ?en ?le ?mm) _ =>
  lazymatch L with context [(_host, Vlong _)] =>
  let b1 := arg_blk en L a1 in let b2 := arg_blk en L a2 in
  lazymatch R with context [mb ?p1 b1 ?o1 _] =>
  lazymatch R with context [mb ?p2 b2 ?o2 (cmv [(Mptr, Vptr ?sb (Ptrofs.repr ?s2)); (Mint64, Vlong (Int64.repr ?n2))])] =>
  lazymatch R with context [mb ?q sb ?bo (map Byte ?X)] =>
  let c2 := off_of s2 bo in
  call_ro f_h1_validate_connect_authority ltac:(idtac; eapply (vconn_nohost_spec _ mm p1 b1 o1 p2 b2 o2 q sb bo X c2 n2);
     [ exact I | first [exists 0; reflexivity | assumption] | first [exists 0; reflexivity | assumption]
     | lia | lia | lia | first [assumption | split; [lia | split; lia]]
     | unfold null_ist, istc, g2_regions; cbn [app map lits2]; pre_pick Hm ])
  end end end end end.

Ltac call_vconn_host :=
  lazymatch goal with HL : temps ?le ?L
      |- reaches (State _ (Scall _ (Evar _h1_validate_connect_authority _) [?a1; ?a2; Etempvar _host _]) _ ?en ?le ?mm) _ =>
  lazymatch L with context [(_host, Vptr hb _)] =>
  repeat match type of HL with context [?t * hidx _] => lazymatch t with 32 => fail | _ => change t with 32 in HL end end;
  host_prep;
  lazymatch goal with Enh : nth_error (hl ?s) (Z.to_nat (hidx ?s)) = Some (?hnp, ?hnl, ?hhp, ?hhl), Hvh : vok _ ?hhp ?hhl,
                      Hm : minv _ _ ?R mm |- _ =>
  let r := find_mb R hb O in
  lazymatch r with (?i, ?X) =>
    apply (minv_perm _ _ _ _ _ (perm_pull _ _ _ (eq_refl : nth_error R i = Some X))) in Hm; cbn [rm_nth] in Hm;
    apply (fun H => hdr_split_vzt _ _ _ _ _ _ _ _ _ _ _ _ (hidx s) _ _ _ _ ltac:(lia) Enh H) in Hm;
    unfold istc in Hm; replace (ho + (32 * hidx s + 16)) with (ho + 32 * hidx s + 16) in HL by lia;
    let ba := arg_blk en L a2 in let bsc := arg_blk en L a1 in
    lazymatch type of Hm with context [mb ?pa ba ?oa (cmv [(Mptr, Vptr bb (Ptrofs.repr ?sa)); (Mint64, Vlong (Int64.repr ?al))])] =>
    lazymatch type of Hm with context [mb ?ps bsc ?osc _] =>
    let aa := off_of sa so in
    let kk := cgoal tt in
    eapply r_call_spec with (fd := Internal f_h1_validate_connect_authority);
    [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
    [ apply call_form; try replace (ho + (32 * hidx s + 16)) with (ho + 32 * hidx s + 16) by lia; eapply (vconn_host_spec kk mm ps bsc osc pa ba oa Writable hb (ho + 32 * hidx s + 16) pbuf bb so x aa al hhp hhl);
      [ exact I | first [exists 0; reflexivity | assumption] | first [exists 0; reflexivity | assumption]
      | apply Z.divide_add_r; [apply Z.divide_add_r; [exact Hho | exists (4 * hidx s); lia] | exists 2; reflexivity]
      | constructor | lia | lia | exact Hx0 | first [assumption | split; [lia | split; lia]] | exact Hvh
      | unfold null_ist, istc, g2_regions; cbn [app map lits2];
        let Hm2 := fresh "Hm2" in
        lazymatch type of Hm with minv ?a ?b (?A :: ?B :: ?C) ?c =>
          assert (Hm2 : minv a b (B :: A :: C) c) by (eapply minv_perm; [apply perm_swap | exact Hm]) end;
        pre_pick Hm2 ]
    | let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
      let le' := fresh "le" in let HL' := fresh "HL" in
      intros v m' [-> [Hs Hu]] le' HL'; cbn [opt_upd] in HL'; norm_temps HL'; clear HL;
      let hl' := fresh "hl'" in let Esn := fresh "Esn" in let Hl' := fresh "Hl'" in
      destruct (vconn_snd x aa al hhp hhl) as (hl' & Esn & Hl');
      let vr := fresh "vr" in let vh := fresh "vh" in let Evc := fresh "Evc" in
      destruct (vconn_m x None aa al (Some (hhp, hhl))) as [vr vh] eqn:Evc; cbn [fst snd] in *; subst vh; cbn [isto] in Hs;
      let Hm' := fresh "Hm" in
      pose proof (minv_call_nth _ _ _ _ _ 1 _ _ Hm eq_refl Hs (fp_istc _ _ _ _ _ _ _ _ _) Hu
                    (fp_hv_fpw fpw m0 hb ho (Int.unsigned hnum) Writable (hidx s) _ _ _ Hfp_hdr ltac:(lia))) as Hm';
      clear Hm Hs Hu; cbn [set_nth] in Hm'; unfold istc in Hm' ]
  end end end end end end.

Ltac hdr_merge :=
  lazymatch goal with Hm : minv _ _ ?R ?mm |- _ =>
  lazymatch R with context [mb ?p hb (ho + 32 * ?ix + 16) ?B] =>
  lazymatch R with context [mb p hb ho ?A] =>
  lazymatch R with context [mb p hb (ho + 32 * ix + 32) ?C] =>
  lazymatch goal with Enh : nth_error ?hl0 (Z.to_nat ix) = Some _ |- _ =>
  let W := constr:([mb p hb ho A; mb p hb (ho + 32 * ix + 16) B; mb p hb (ho + 32 * ix + 32) C]) in
  let F := rm_all W R in
  let Hp := fresh "Hp" in
  assert (Hp : Permutation R (W ++ F)) by (cbn [app]; perm_solve);
  apply (minv_perm _ _ _ _ _ Hp) in Hm; clear Hp; cbn [app] in Hm;
  apply (hdr_merge_vzt _ _ _ _ p hb ho _ _ _ _ _ ix _ _ _ _ _ ltac:(lia) Enh ltac:(lia)) in Hm;
  [ | rewrite cmv_app, !length_app, hdrs_len, ?length_skipn;
      repeat match goal with |- context [length (cmv ?t)] => lazymatch t with HdBase.hdrs_c _ _ _ => fail | _ =>
        let n := eval vm_compute in (length (cmv t)) in change (length (cmv t)) with n end end;
      lia ]
  end end end end end.

Ltac call_istptr_sl :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _istptr _) [Efield (Efield (Evar _sl _) _rq _) _u _]) _ (env_of ?bf) ?le ?mm) _ =>
  lazymatch R with context [mb ?pu (bf _sl) 0 (cmv (_ :: _ :: (Mptr, ?vp) :: (Mint64, Vlong ?ln) :: _))] =>
  eapply r_call_spec with (fd := Internal f_istptr);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; eapply (istptr_spec _ mm (bf _sl) 16 pu vp ln);
    [ exact I | let Hm2 := fresh "Hm2" in pose proof Hm as Hm2; split_sl Hm2;
                lazymatch type of Hm2 with minv _ _ ?R2 _ =>
                  let i := find_mb R2 constr:(bf _sl) O in lazymatch i with (?n, _) =>
                  exact (seps_nth _ _ (S n) _ (minv_seps _ _ _ _ Hm2) eq_refl) end end
    | exists 2; reflexivity | exact I ]
  | let v := fresh "v" in let m' := fresh "m" in let Hu := fresh "Hu" in let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [-> Hu] le' HL'; cbn [opt_upd] in HL'; norm_temps HL';
    let Hm' := fresh "Hm" in pose proof (minv_ro _ _ _ _ _ Hm Hu) as Hm'; clear Hm Hu HL ]
  end end.

(** [host->ptr] with [host == NULL]: [h1_validate_connect_authority]
    gives [-2] only with a Host header. *)
Ltac vnull_contra :=
  lazymatch goal with |- reaches (State _ (Sset _ (Efield (Ederef (Etempvar _host _) _) _ptr _)) _ _ _ _) _ =>
  lazymatch goal with H : context [fst (vconn_m ?X None ?a ?l None)] |- _ =>
    let E := fresh "E" in
    destruct (vconn_none X a l) as [E|E]; exfalso;
    repeat match goal with H : context [Int.repr (fst (vconn_m X None a l None))] |- _ =>
      lazymatch type of H with
      | temps _ _ => clear H
      | _ => rewrite E in H; first [ (vm_compute in H; discriminate H) | clear H ] end end;
    fail
  end end.

(** [host->ptr] read from the table: the value's region first. *)
Ltac host_load :=
  lazymatch goal with |- reaches (State _ (Sset _ (Efield (Ederef (Etempvar _host _) _) _ptr _)) _ _ _ _) _ =>
  lazymatch goal with Hm : minv _ _ ?R _ |- _ =>
  lazymatch R with context [mb ?p hb (ho + 32 * ?ix + 16) ?B] =>
    let W := constr:([mb p hb (ho + 32 * ix + 16) B]) in let F := rm_all W R in
    let Hp := fresh "Hp" in
    assert (Hp : Permutation R (W ++ F)) by (cbn [app]; perm_solve);
    apply (minv_perm _ _ _ _ _ Hp) in Hm; clear Hp; cbn [app] in Hm;
    let Hal := fresh "Hal" in
    assert (Hal : (8 | ho + 32 * ix + 16)) by
      (apply Z.divide_add_r; [apply Z.divide_add_r; [exact Hho | exists (4 * ix); lia] | exists 2; reflexivity]);
    let HF := fresh "HF" in
    lazymatch goal with Hm' : minv _ _ (?Y :: _) ?mm, HL : temps ?le _ |- reaches (State _ _ _ _ ?le ?mm) _ =>
      pose proof (minv_get _ _ _ _ 0 Y Hm' eq_refl) as HF end;
    lazymatch goal with HL : temps ?le _ |- reaches (State _ _ _ _ ?le _) _ =>
    eapply (r_set_g _ _ _ _ _ _ _ _ _ _ _ HL);
    [ eapply eval_Elvalue;
      [ eapply eval_Efield_struct_off;
        [ eapply eval_Elvalue; [eapply eval_Ederef; apply eval_Etempvar; apply HL; reflexivity | apply deref_loc_copy; reflexivity]
        | reflexivity | reflexivity ]
      | eapply deref_loc_value; [reflexivity|];
        rewrite Ptrofs.add_zero;
        replace (ho + 32 * ix + 16) with (ho + 32 * ix + 16 + Z.of_nat 0) by lia;
        eapply mb_loadv; [exact HF | reflexivity | change (align_chunk Mptr) with 8; change (Z.of_nat 0) with 0; rewrite Z.add_0_r; exact Hal] ]
    | vnorm_eq | new_temps ] end;
    clear Hal HF
  end end end.

Ltac hs_simpl2 := cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl
  hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd hset_fl hset_len hset_idx hset_hl hset_hc hadd hlbl_id] in *.

(** [F] without its tail [Rk]. *)
Ltac strip_tl F Rk :=
  lazymatch F with
  | Rk => constr:(@nil massert)
  | ?l ++ Rk => l
  | ?a :: ?F' => let r := strip_tl F' Rk in constr:(a :: r)
  end.

Ltac relx_tac :=
  lazymatch goal with |- _ ?mm => lazymatch goal with Hm : minv _ _ _ mm |- _ => try unfold HdBase.h1cH in Hm end end;
  lazymatch goal with |- _ ?s ?le ?mm => lazymatch goal with Hm : minv _ _ ?R mm, HL : temps le _ |- _ =>
  unfold RELX; try unfold HdBase.h1cH; hs_simpl2; split; [unfold TLX; hs_simpl2; solve_temps HL|];
  try unfold slc, ist_v; try (lazymatch goal with E : meth sl0 = Some _ |- _ => rewrite E end); cbn [methc app];
  try (lazymatch goal with |- exists _, minv _ _ (_ :: mb ?p ?bm ?om ?X :: _) _ /\ _ => lazymatch R with context [mb p bm om ?Y] => change X with Y end end);
  try (lazymatch goal with |- exists _ _, minv _ _ (_ :: mb ?p ?bm ?om ?X :: _) _ /\ _ => lazymatch R with context [mb p bm om ?Y] => change X with Y end end);
  lazymatch goal with |- exists F, minv _ _ (?a :: ?b :: F ++ ?Rk) _ /\ _ =>
    let F := rm_all constr:([a; b]) R in let F0 := strip_tl F Rk in
    exists F0; split; [eapply minv_perm; [|exact Hm]; cbn [app]; perm_solve | split; [locs_tac | keep_tac]] end end end.

Ltac reld_tac :=
  lazymatch goal with |- _ ?mm => lazymatch goal with Hm : minv _ _ _ mm |- _ => try unfold HdBase.h1cH in Hm end end;
  lazymatch goal with |- _ ?s ?t ?le ?mm => lazymatch goal with Hm : minv _ _ ?R mm, HL : temps le _ |- _ =>
  unfold RELD; try unfold HdBase.h1cH; hs_simpl2; split; [unfold TLX; hs_simpl2; solve_temps HL|];
  try unfold slc, ist_v; try (lazymatch goal with E : meth sl0 = Some _ |- _ => rewrite E end); cbn [methc app];
  try (lazymatch goal with |- exists _, minv _ _ (_ :: mb ?p ?bm ?om ?X :: _) _ /\ _ => lazymatch R with context [mb p bm om ?Y] => change X with Y end end);
  try (lazymatch goal with |- exists _ _, minv _ _ (_ :: mb ?p ?bm ?om ?X :: _) _ /\ _ => lazymatch R with context [mb p bm om ?Y] => change X with Y end end);
  lazymatch goal with |- exists F ht, minv _ _ (?a :: ?b :: mb ?p ?hb ?ho (cmv ?tb ++ _) :: F ++ ?Rk) _ /\ _ =>
    lazymatch R with context [mb p hb ho (cmv tb ++ ?ht)] =>
    let F := rm_all constr:([a; b; mb p hb ho (cmv tb ++ ht)]) R in let F0 := strip_tl F Rk in
    exists F0, ht; split; [eapply minv_perm; [|exact Hm]; cbn [app]; perm_solve | split; [locs_tac | keep_tac]] end end end end.


(** ** Evaluating the model at an exit *)
Ltac lit_int_compute :=
  repeat match goal with
  | H : Int.eq (Int.repr ?a) _ = _ |- _ =>
      lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; vm_compute in H;
      first [discriminate H | clear H]
  | H : negb (Int.eq (Int.repr ?a) _) = _ |- _ =>
      lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; vm_compute in H;
      first [discriminate H | clear H]
  | H : Int.lt (Int.repr ?a) _ = _ |- _ =>
      lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; vm_compute in H;
      first [discriminate H | clear H]
  | H : negb (Int.lt (Int.repr ?a) _) = _ |- _ =>
      lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; vm_compute in H;
      first [discriminate H | clear H]
  end.

Ltac lf_norm0 :=
  cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl
       hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd hset_fl hset_len hset_idx hset_hl hset_hc];
  try (lazymatch goal with Emt : meth sl0 = Some _ |- _ => rewrite Emt end);
  try (lazymatch goal with Esch : scheme_m _ _ _ = _ |- _ => rewrite Esch end);
  try unfold auth_m;
  try (lazymatch goal with Eas : auth_scan _ _ _ _ _ = _ |- _ => rewrite Eas end);
  cbv beta iota zeta;
  repeat (lazymatch goal with Ep : port_m ?X ?a ?l = _ |- context [port_m ?X ?a ?l] => rewrite Ep end);
  rewrite ?host_of_pi;
  try (lazymatch goal with Eho : host_of ?s = Some _ |- _ => rewrite Eho end);
  try (lazymatch goal with
       | Hc : negb (Int.eq (Int.repr (hidx ?s)) (Int.neg (Int.repr 1))) = false, Hi : hidx ?s = -1 \/ _ |- _ =>
           let E := fresh "Ehn" in
           assert (E : host_of s = None) by
             (apply negb_eq_false in Hc; apply int_eq_m1 in Hc; [|destruct Hi; lia];
              apply Z.eqb_eq in Hc; unfold host_of; rewrite Hc; reflexivity);
           rewrite E
       | Hc : Int.eq (Int.repr (hidx ?s)) (Int.neg (Int.repr 1)) = true, Hi : hidx ?s = -1 \/ _ |- _ =>
           let E := fresh "Ehn" in
           assert (E : host_of s = None) by
             (apply int_eq_m1 in Hc; [|destruct Hi; lia];
              apply Z.eqb_eq in Hc; unfold host_of; rewrite Hc; reflexivity);
           rewrite E
       end);
  repeat (lazymatch goal with E : vconn_m ?X ?sc ?a ?l ?h = (_, _) |- context [vconn_m ?X ?sc ?a ?l ?h] => rewrite E end);
  try (lazymatch goal with |- context [vconn_m ?X None ?a ?l None] =>
         let vr := fresh "vr" in let vh := fresh "vh" in let Evc := fresh "Evc" in let Evh := fresh "Evh" in
         pose proof (vconn_snd_none X a l) as Evh;
         destruct (vconn_m X None a l None) as [vr vh] eqn:Evc; cbn [fst snd] in Evh |- *; subst vh;
         repeat match goal with H : context [fst (vconn_m X None a l None)] |- _ => rewrite Evc in H; cbn [fst] in H end end);
  repeat (lazymatch goal with Evc : vconn_m ?X ?sc ?a ?l ?h = (?vr, _) |- _ =>
         is_var vr; let R := fresh "Rv" in pose proof (vconn_range X sc a l h) as R; rewrite Evc in R; cbn [fst] in R;
         destruct R as [R|[R|R]]; subst vr end);
  repeat (lazymatch goal with H : context [Int.repr (vmis_m ?X ?sc ?a ?l ?ha ?hl)] |- _ =>
         let R := fresh "Rm" in destruct (vmis_range X sc a l ha hl) as [R|R]; rewrite R in * end);
  repeat match goal with H : context [fst (?a, ?b)] |- _ => cbn [fst] in H end;
  lit_int_compute;
  unfold lsub, s_http, s_https, lit, s2bytes, ub, bu, iand in *;
  change (Int.or (Int.repr 2048) (Int.repr 4)) with (Int.repr 2052) in *;
  rewrite ?(sgn_ub _ 42), ?(sgn_ub _ 47) by lia;
  cbv beta iota zeta; cbn [negb andb orb];
  use_conds; decide_conds; cbv beta iota zeta; cbn [negb andb orb]; use_conds; decide_conds; cbv beta iota zeta; cbn [negb andb orb].

Ltac lf_norm := try unfold ladd; lf_norm0.

Ltac lf_close Hk :=
  lazymatch goal with |- _ ?S => let SS := fresh "SS" in set (SS := S); lf_norm; subst SS end;
  cbn [POSTL hlbl_id];
  first
    [ exact I
    | do 2 eexists; split;
      [ unfold HdBase.atl; do 2 eexists; split; [vm_compute; reflexivity | right; eexists; split; [|reflexivity]; cbn [call_cont]; exact Hk]
      | relx_tac ] ].

Ltac tail_minv :=
  rewrite ?tbl_term, ?tbl_host; hs_simpl2;
  try unfold slc, ist_v; try (lazymatch goal with E : meth sl0 = Some _ |- _ => rewrite E end); cbn [methc app];
  lazymatch goal with Hm : minv _ _ ?Rm ?mm |- minv _ _ _ ?mm =>
  try unfold HdBase.h1cH in Hm |- *;
  lazymatch goal with Hm : minv _ _ ?Rm ?mm |- minv _ _ (?a :: mb ?pb bm om ?X :: mb ?p hb ho (cmv ?T ++ ?ht) :: ?d :: ?R) ?mm =>
    lazymatch Rm with context [mb pb bm om ?Y] => change X with Y end;
    first [ lazymatch Rm with context [mb p hb ho (cmv T ++ ?ht0)] => unify ht ht0 end
          | lazymatch Rm with context [mb p hb ho (cmv ?T0 ++ ?ht0)] => replace T with T0 by reflexivity; unify ht ht0 end ]
  end;
  lazymatch goal with Hm : minv _ _ ?Rm ?mm |- minv _ _ (?a :: ?b :: ?c :: ?d :: ?R ++ ?Rk) ?mm =>
    let F := rm_all constr:([a; b; c; d]) Rm in let F0 := strip_tl F Rk in unify R F0;
    eapply minv_perm; [|exact Hm]; cbn [app]; perm_solve end end.

Ltac tail_close :=
  lazymatch goal with |- reaches (State _ (Ssequence (Sset _state (Econst_int (Int.repr 27) _)) _) _ _ _ _) _ =>
  lazymatch goal with |- reaches ?S _ => let SS := fresh "SS" in set (SS := S); lf_norm; subst SS end;
  try hdr_merge;
  lazymatch goal with |- reaches (State ?f ?st ?k ?e ?le ?m) ?P => change (reaches (State f st (lf_k kc) e le m) P) end;
  lazymatch goal with Hk : call_cont (lf_k kc) = kc |- _ =>
  eapply (tail_ok kc bf m0 fpw bb so vslp bm om h_state h_next h_ec h_es hb ho rules sk sl0 Ry (mb pbuf bb so (map Byte x)) Hkc Hom Hfp_h1m Hfp_hdng);
  [ exact Hk
  | hs_simpl2; apply and2052; assumption
  | unfold TLX; hs_simpl2; lazymatch goal with HL : temps ?le _ |- temps ?le _ => solve_temps HL end
  | tail_minv | locs_tac | keep_tac ] end end.

Ltac tail_closek :=
  lazymatch goal with |- reaches (State _ (Ssequence (Sset _state (Econst_int (Int.repr 27) _)) _) _ _ _ _) _ =>
  lazymatch goal with |- reaches ?S _ => let SS := fresh "SS" in set (SS := S); lf_norm; subst SS end;
  try hdr_merge;
  lazymatch goal with Hk : call_cont _ = kc |- _ =>
  eapply (tail_ok kc bf m0 fpw bb so vslp bm om h_state h_next h_ec h_es hb ho rules sk sl0 Ry (mb pbuf bb so (map Byte x)) Hkc Hom Hfp_h1m Hfp_hdng);
  [ exact Hk
  | hs_simpl2; apply and2052; assumption
  | unfold TLX; hs_simpl2; lazymatch goal with HL : temps ?le _ |- temps ?le _ => solve_temps HL end
  | tail_minv | locs_tac | keep_tac ] end end.

Ltac lcall ::=
  lazymatch goal with |- reaches (State _ (Scall _ (Evar ?fid _) _) _ _ _ _) _ =>
    lazymatch fid with
    | _http_get_host_port => call_ghp2
    | _http_is_default_port => call_dp2
    | _isteqi => call_isteq_env
    | _istlen => call_acc f_istlen istlen_spec
    | _isttest => call_isttest
    | _istptr => first [call_istptr_sl | call_acc f_istptr istptr_spec]
    | _h1_validate_mismatch_authority => call_vmis
    | _h1_validate_connect_authority => first [call_vconn_host | call_vconn_null]
    end end.

Ltac lrun2 := repeat (first [at_tail; fail 1 | at_add; fail 1 | progress ltu_norm | step | hcall | call_ist2g | call_sethdr_g | call_upi
                            | call_istlen_sl | call_pscheme | call_pauth | call_auth_g | lcall | host_copy | host_load | fmt_split | split_ifd]).

Lemma mb_ne m p b o l p' b' l' F :
  m |= mb p b o l ** (mb p' b' o l' ** F) -> (0 < length l)%nat -> (0 < length l')%nat -> b <> b'.
Proof.
  intros H L1 L2 E; subst b'. apply (sep_disj _ _ _ b o H).
  - cbn. split; [reflexivity | lia].
  - left. cbn. split; [reflexivity | lia].
Qed.

Ltac ne_tac b1 b2 :=
  lazymatch goal with Hm : minv _ _ ?R _ |- _ =>
  lazymatch R with context [mb ?p1 b1 0 ?l1] =>
  lazymatch R with context [mb ?p2 b2 0 ?l2] =>
  let F := rm_all constr:([mb p1 b1 0 l1; mb p2 b2 0 l2]) R in
  let Hp := fresh "Hp" in
  assert (Hp : Permutation R (mb p1 b1 0 l1 :: mb p2 b2 0 l2 :: F)) by (perm_solve);
  let Hs := fresh "Hs" in
  pose proof (minv_seps _ _ _ _ (minv_perm _ _ _ _ _ Hp Hm)) as Hs; clear Hp; cbn [seps] in Hs;
  let Hn := fresh "Hne" in
  assert (Hn : b1 <> b2) by (apply (mb_ne _ _ _ _ _ _ _ _ _ Hs);
        repeat match goal with E : length (cmv ?c) = _ |- context [length (cmv ?c)] => rewrite E end;
        first [lia | vm_compute; lia]);
  clear Hs
  end end end.

Ltac solve_disj ::=
  first [ left; assumption | left; apply not_eq_sym; assumption
        | simpl_ge;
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
      end ] ].

Ltac cslot :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Sassign (Ederef (Ebinop Oadd (Etempvar _hdr _) (Etempvar _hdr_count _) _) _) _) ?k (env_of ?bf) ?le ?mm) _ =>
  lazymatch L with context [(_hdr_count, Vint (Int.repr ?n))] =>
  let ri := find_mb R hb O in
  lazymatch ri with (?i, mb _ _ _ (cmv (?P ++ ?T) ++ ?ht0)) =>
  eapply (copy_slot bf m0 fpw hb ho k le L mm R i P T ht0 n _ HL);
  [ solve_assoc | solve_assoc
  | rewrite hdrs_len; lia
  | reflexivity
  | pose proof Hhn; change Int.max_signed with 2147483647 in *; change Int.max_unsigned with 4294967295; lia
  | exact Hho | lia
  | rewrite ?length_skipn; lia
  | exact Hm | reflexivity
  | right; intros ?o ?Ho; apply Hfp_hdr; lia
  | let m' := fresh "m" in let Hm' := fresh "Hm" in intros m' Hm'; cbn [set_nth] in Hm'; clear Hm ]
  end end end.

Ltac cmvlen_in H :=
  repeat match type of H with context [length (cmv ?c)] =>
    let E := fresh "El" in
    first [ assert (E : length (cmv c) = 32%nat) by reflexivity
          | assert (E : length (cmv c) = 16%nat) by reflexivity ]; rewrite E in H; clear E end.
Ltac cmvlen :=
  repeat match goal with |- context [length (cmv ?c)] =>
    let E := fresh "El" in
    first [ assert (E : length (cmv c) = 32%nat) by reflexivity
          | assert (E : length (cmv c) = 16%nat) by reflexivity ]; rewrite E; clear E end.

Ltac shd :=
  lazymatch goal with |- reaches (State _ (Scall None (Evar _http_set_hdr _) _) _ _ _ _) _ =>
  lazymatch goal with Hm : minv _ _ _ _ |- _ =>
  rewrite reg_split3 in Hm;
  lazymatch type of Hm with minv _ _ ?R2 _ => let r := find_mb R2 (bf _new_host) O in lazymatch r with (_, ?x) =>
    lazymatch x with mb ?pv ?b ?o (cmv [(Mptr, Vptr ?vb ?vo); (Mint64, Vlong ?vl)]) =>
      change x with (mb pv b o (cmv [(Mptr, Vptr vb vo); (Mint64, Vlong vl)])) in Hm end end end end;
  lazymatch goal with Hm : minv ?m0 ?fpw ?R ?mm, HL : temps ?le ?L
      |- reaches (State _ (Scall None (Evar _http_set_hdr _) [Ebinop Oadd _ ?ei _; Evar ?nid _; Evar ?vid _]) _ (env_of ?bf) ?le ?mm) _ =>
  lazymatch L with context [(_hdr_count, Vint (Int.repr (?c + 1)))] =>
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
  eapply (sethdr_gen bf m0 fpw hb ho _ le L mm F _ pre ht c ei nid vid pn pv nb no nl vb vo vl HL);
  [ solve_assoc
  | intros;
    let Es := fresh "Es" in
    assert (Es : Int.repr c = Int.sub (Int.repr (c + 1)) (Int.repr 1))
      by (unfold Int.sub; pose proof Hhn; change Int.max_signed with 2147483647 in *;
          rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); f_equal; lia);
    rewrite Es; clear Es;
    eapply eval_Ebinop; [apply eval_Etempvar; apply (temps_get _ _ _ _ HL); solve_assoc | apply eval_Econst_int | cbn; reflexivity]
  | reflexivity
  | rewrite ?cmv_app, ?length_app, ?hdrs_len; cbn [length]; lia
  | pose proof Hhn; change Int.max_signed with 2147483647 in *; change Int.max_unsigned with 4294967295; lia
  | assumption | assumption
  | lazymatch goal with Hfx : forall id, In id _ -> ~ Mem.valid_block _ _ |- _ => apply Hfx; simpl; tauto end
  | lazymatch goal with Hfx : forall id, In id _ -> ~ Mem.valid_block _ _ |- _ => apply Hfx; simpl; tauto end
  | reflexivity | reflexivity
  | let o := fresh "o" in let Ho := fresh "Ho" in intros o Ho; apply Hfp_hdr;
    rewrite ?length_app, ?cmv_app, ?length_app, ?hdrs_len, ?length_skipn in Ho; cmvlen_in Ho; lia
  | rewrite ?length_app, ?length_skipn; cmvlen; lia
  | exact Hm
  | let le' := fresh "le" in let m' := fresh "m" in let HL' := fresh "HL" in let Hm' := fresh "Hm" in
    intros le' m' HL' Hm'; clear HL Hm;
    rewrite reg_join in Hm' by reflexivity; rewrite <- app_assoc in Hm' ]
  end end end end end end end.

Ltac lrun3 := repeat (first [at_tail; fail 1 | progress ltu_norm | step | hcall | call_ist2g | shd | cslot | call_upi
                            | call_istlen_sl | call_pscheme | call_pauth | call_auth_g | lcall | host_copy | host_load | fmt_split | split_ifd]).

Definition Tt (np : Z) : list cell :=
  [(Mptr, Vptr bb (Ptrofs.repr (so + (sk + np)))); (Mint64, Vlong (Int64.repr 0));
   (Mptr, Vptr 47%positive (Ptrofs.repr 0)); (Mint64, Vlong (Int64.repr 0))].

(** The block that adds a Host header from the authority, then the tail. *)
Lemma add_ok K0 s sch aa al le m R ht cN cP c1 c2 :
  call_cont K0 = kc -> call_cont (lf_k kc) = kc ->
  (forall le m P, reaches (State fmain lf_tail (lf_k kc) e le m) P -> reaches (State fmain Sskip K0 e le m) P) ->
  Int.eq (Int.and (hflags s) (Int.repr 2052)) Int.zero = true ->
  Z.of_nat (length (hl s)) = hhc s -> (hidx s = -1 \/ 0 <= hidx s < hhc s) -> hhc s < Int.unsigned hnum ->
  vok x aa al -> (match sch with Some (sa, sn) => vok x sa sn | None => True end) ->
  temps le [(_ptr, Vptr bb (Ptrofs.repr (so + hpi s))); (_start, Vptr bb (Ptrofs.repr (so + sk))); (_skip, Vint (Int.repr sk));
            (_state, Vint (Int.repr (hst s))); (_h1m__1, Vptr bm (Ptrofs.repr om)); (_slp, vslp); (_skip_update, Vint Int.zero);
            (_ret__1, Vint (Int.repr 0)); (_host_idx, Vint (Int.repr (hidx s))); (_hdr, Vptr hb (Ptrofs.repr ho));
            (_bad_authority, Vint Int.zero); (_hdr_count, Vint (Int.repr (hhc s + 1))); (_hdr_num, Vint hnum)] ->
  length (cmv cN) = 16%nat -> length (cmv cP) = 16%nat -> length (cmv c1) = 16%nat -> length (cmv c2) = 16%nat ->
  Z.of_nat (length ht) = 32 * (Int.unsigned hnum - hhc s - 1) ->
  minv m0 fpw (mb Freeable (bf _sl) 0 (cmv (slc bb so sl0)) ::
               mb Writable bm om (cmv (HdBase.h1cH h_state h_next h_ec h_es (hflags s) (hcl s) (hbl s))) ::
               mb Writable hb ho (cmv (HdBase.hdrs_c bb so (hl s) ++ Tt (hsol s)) ++ ht) ::
               mb Writable b_hdng 0 (cmv (hdng_c rules (hfound s) (hfixed s))) ::
               mb Freeable (bf _authority) 0 (cmv (istc bb (so + aa) al)) ::
               mb Freeable (bf _scheme) 0 (cmv (isto bb so sch)) ::
               mb Freeable (bf _new_host) 0 (cmv cN) :: mb Freeable (bf _port) 0 (cmv cP) ::
               mb Freeable (bf __res__1) 0 (cmv c1) :: mb Freeable (bf __res__2) 0 (cmv c2) ::
               mb pbuf bb so (map Byte x) :: g2_regions ++ R ++ Ry) m ->
  (forall id n, In (id, n) LOCSZ -> ~ In id [_authority; _scheme; _new_host; _port; __res__1; __res__2] -> lin bf R id n) ->
  reaches (State fmain lf_add K0 e le m)
          (POSTL (lf_k kc) (ladd rules hnum x sch aa al s 0 (map EBuf (hl s) ++ [ETerm (hsol s)]))).
Proof.
  intros Hk0 Hk HK0 H2052 Hlen Hidx Hcnt Hva Hvs HL Ln Lp L1 L2 Hht Hm Hlr.
  pose proof Hbuf as [?Hb1 ?Hb2]. pose proof Hom as (?Ho1 & ?Ho2 & ?Ho3). unfold nb in *.
  destruct Hmeth as (mt & Emt & Hmt).
  pose proof Hva as (?Va1 & ?Va2 & ?Va3).
  unfold g2_regions in Hm; cbn [app map lits2] in Hm. unfold Tt in Hm.
  unfold slc, ist_v in Hm; rewrite Emt in Hm; cbn [methc app] in Hm.
  destruct sch as [[sa sn]|]; cbn [isto] in Hm; [destruct Hvs as (?Vs1 & ?Vs2 & ?Vs3)|]; unfold istc, null_ist in Hm.
  all: pose proof (Hfr_x _new_host ltac:(simpl; tauto)) as Fr_new_host;
       pose proof (Hfr_x _port ltac:(simpl; tauto)) as Fr_port;
       pose proof (Hfr_x __res__1 ltac:(simpl; tauto)) as Fr__res__1;
       pose proof (Hfr_x __res__2 ltac:(simpl; tauto)) as Fr__res__2;
       pose proof (Hfr_x _authority ltac:(simpl; tauto)) as Fr_authority;
       pose proof (Hfr_x _scheme ltac:(simpl; tauto)) as Fr_scheme.
  all: ne_tac (bf _new_host) (bf _authority); ne_tac (bf _port) (bf __res__2).
  all: unfold lf_add.
  all: lrun3.
  all: repeat match goal with H : Int.eq (Int.repr (hidx ?s)) (Int.neg (Int.repr 1)) = ?b |- _ =>
         let H' := fresh "Ehi" in
         assert (H' := int_eq_m1 (hidx s) b ltac:(destruct Hidx; pose proof Hhn; change Int.max_signed with 2147483647 in *; lia) H); clear H end.
  all: try (lazymatch goal with |- reaches (State _ (Sgoto _) _ _ _ _) _ => idtac end; apply reaches_now; lf_close Hk0).
  all: try (lazymatch goal with |- reaches (State _ Sskip ?K _ _ _) _ => is_var K; apply HK0 end).
  all: lazymatch goal with |- reaches (State _ lf_tail _ _ _ _) _ => unfold lf_tail end; tail_close.
Qed.

Ltac fit_one Rm a :=
  lazymatch a with mb _ ?b _ _ =>
    let r := find_mb Rm b O in
    lazymatch r with (_, ?y) => unify a y; change a with y end end.

Ltac fit_pre l :=
  lazymatch l with
  | ?a :: ?l' => let r := fit_pre l' in constr:(a :: r)
  | _ => constr:(@nil massert)
  end.

Ltac fit_tl l := lazymatch l with _ :: ?l' => fit_tl l' | _ => l end.

Ltac fit_minv :=
  lazymatch goal with Hm : minv _ _ ?Rm ?mm |- minv _ _ ?G ?mm =>
  let W := fit_pre G in
  let rec go l := lazymatch l with ?a :: ?l' => fit_one Rm a; go l' | _ => idtac end in
  go W end;
  lazymatch goal with Hm : minv _ _ ?Rm ?mm |- minv _ _ ?G ?mm =>
  let W := fit_pre G in
  let F := rm_all W Rm in
  let T := fit_tl G in
  first [ lazymatch T with ?Re ++ ?Rk => is_evar Re; let F0 := strip_tl F Rk in unify Re F0 end | unify T F ];
  eapply minv_perm; [|exact Hm]; cbn [app]; perm_solve end.

Lemma post_seq st K r S : POSTL (Kseq st K) r S -> reaches S (POSTL K r).
Proof.
  destruct r; cbn [LastBase.POSTL]; intros H.
  - apply reaches_now; exact H.
  - apply reaches_now; exact I.
  - destruct H as (le' & m' & -> & HR). apply r_break_seq. apply reaches_now. exists le', m'; split; [reflexivity | exact HR].
Qed.

Ltac kfold K :=
  first [ let _ := constr:(eq_refl : K = lf_k kc) in constr:(lf_k kc)
        | lazymatch K with Kseq ?st ?K' => let r := kfold K' in constr:(Kseq st r) end ].

Ltac add_close :=
  at_add;
  lazymatch goal with |- reaches ?S _ => let SS := fresh "SS" in set (SS := S); lf_norm0; subst SS end;
  try hdr_merge;
  lazymatch goal with |- reaches (State ?f ?st ?K ?e ?le ?m) ?P => change (reaches (State f lf_add K e le m) P) end;
  lazymatch goal with Hk : call_cont (lf_k kc) = kc, Hm : minv _ _ ?Rm _ |- reaches (State _ _ ?K _ _ _) _ =>
  let cN := lazymatch Rm with context [mb _ (bf _new_host) 0 (cmv ?c)] => c end in
  let cP := lazymatch Rm with context [mb _ (bf _port) 0 (cmv ?c)] => c end in
  let c1 := lazymatch Rm with context [mb _ (bf __res__1) 0 (cmv ?c)] => c end in
  let c2 := lazymatch Rm with context [mb _ (bf __res__2) 0 (cmv ?c)] => c end in
  let h0 := lazymatch Rm with context [mb _ hb ho (cmv _ ++ ?h)] => h end in
  lazymatch goal with |- reaches _ ?PP => lazymatch PP with context [ladd _ _ _ ?sch ?aa ?al ?s' _ _] =>
  eapply (add_ok K s' sch aa al _ _ _ h0 cN cP c1 c2);
    [ cbn [call_cont]; exact Hk
    | exact Hk
    | let le' := fresh "le" in let m' := fresh "m" in let P' := fresh "P" in let H' := fresh "H" in intros le' m' P' H';
      apply r_skip_seq; repeat apply r_break_seq; first [apply r_break_switch; apply r_skip_seq; exact H' | exact H']
    | hs_simpl2; assumption
    | hs_simpl2; rewrite ?set_hvl_length; assumption
    | hs_simpl2; first [assumption | lia]
    | hs_simpl2; assumption
    | unfold vok; lia
    | cbn; first [exact I | unfold vok; lia]
    | hs_simpl2; lazymatch goal with HL : temps ?le _ |- temps ?le _ => solve_temps HL end
    | first [assumption | reflexivity] | first [assumption | reflexivity]
    | first [assumption | reflexivity] | first [assumption | reflexivity]
    | hs_simpl2; rewrite ?length_skipn; lia
    | unfold g2_regions, Tt, istc, isto, null_ist; cbn [app map lits2];
      unfold slc, ist_v; try (lazymatch goal with E : meth sl0 = Some _ |- _ => rewrite E end); cbn [methc app];
      try unfold HdBase.h1cH; lazymatch goal with Hm' : minv _ _ _ _ |- _ => try unfold HdBase.h1cH in Hm' end;
      hs_simpl2; fit_minv
    | let id := fresh "id" in let n := fresh "n" in let Hi := fresh "Hi" in let Hne := fresh "Hne" in
      intros id n Hi Hne; cbn [LOCSZ In] in Hi;
      repeat (destruct Hi as [Hi | Hi]; [injection Hi as <- <-; first [exfalso; apply Hne; cbn [In]; tauto | solve [lin_tac]] |]);
      lazymatch type of Hi with False => destruct Hi end ]
  end end end.

Lemma step_lastlf s S le m c c26 ht yc :
  atl (hlbl_id LastLf') S le m -> WFH s -> Z.of_nat (length (hl s)) = hhc s ->
  (forall i np nl hp hln, nth_error (hl s) i = Some (np, nl, hp, hln) -> vok x hp hln) ->
  (hidx s = -1 \/ 0 <= hidx s < hhc s) ->
  lxok c -> lyok yc ->
  temps le (TLH s) -> minv m0 fpw (RPH s c26 ht ++ EXT bf c ++ g2_regions ++ LY bf yc ++ Ry) m ->
  length (cmv c26) = 16%nat -> Z.of_nat (length ht) = 32 * (Int.unsigned hnum - hhc s) ->
  reaches S (POSTL (lf_k kc) (lstep cc rules hnum sl0 x s)).
Proof.
  intros Hat Hw Hlen Hvok Hidx Hlx Hly HL Hm Hc26 Hht.
  assert (Hk : call_cont (lf_k kc) = kc) by (unfold lf_k; vm_compute; pose proof Hkc as Hkc'; destruct kc; cbn in Hkc' |- *; first [contradiction | reflexivity]).
  destruct c as [cn cv cbl c13 c14 c15 c16 c17 c18 c19 c20 c21].
  destruct Hlx as (Ln & Lv & Lbl & L13 & L14 & L15 & L16 & L17 & L18 & L19 & L20 & L21).
  destruct Lbl as [vbl Ebl]; cbn [l_bl] in Ebl; subst cbl.
  destruct yc as [yp ys ya yh yuh yup ynh ypt y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12].
  destruct Hly as (Yp & Ys & Ya & Yh & Yuh & Yup & Ynh & Ypt & Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12).
  cbn [l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21 y_parser y_scheme y_auth y_host y_uhost y_uport y_nhost y_port
       y_1 y_2 y_3 y_4 y_5 y_6 y_7 y_8 y_9 y_10 y_11 y_12] in *.
  eapply reaches_atl; [exact Hat|]; clear Hat; at_label.
  pose proof (Hfr_x _parser ltac:(simpl; tauto)) as Fr_parser.
  pose proof (Hfr_x _scheme ltac:(simpl; tauto)) as Fr_scheme.
  pose proof (Hfr_x _authority ltac:(simpl; tauto)) as Fr_authority.
  pose proof (Hfr_x _host__1 ltac:(simpl; tauto)) as Fr_host__1.
  pose proof (Hfr_x _uri_host ltac:(simpl; tauto)) as Fr_uri_host.
  pose proof (Hfr_x _uri_port ltac:(simpl; tauto)) as Fr_uri_port.
  pose proof (Hfr_x _new_host ltac:(simpl; tauto)) as Fr_new_host.
  pose proof (Hfr_x _port ltac:(simpl; tauto)) as Fr_port.
  pose proof (Hfr_x __res__1 ltac:(simpl; tauto)) as Fr__res__1.
  pose proof (Hfr_x __res__2 ltac:(simpl; tauto)) as Fr__res__2.
  pose proof (Hfr_x __res__3 ltac:(simpl; tauto)) as Fr__res__3.
  pose proof (Hfr_x __res__4 ltac:(simpl; tauto)) as Fr__res__4.
  pose proof (Hfr_x __res__5 ltac:(simpl; tauto)) as Fr__res__5.
  pose proof (Hfr_x __res__6 ltac:(simpl; tauto)) as Fr__res__6.
  pose proof (Hfr_x __res__7 ltac:(simpl; tauto)) as Fr__res__7.
  pose proof (Hfr_x __res__8 ltac:(simpl; tauto)) as Fr__res__8.
  pose proof (Hfr_x __res__9 ltac:(simpl; tauto)) as Fr__res__9.
  pose proof (Hfr_x __res__10 ltac:(simpl; tauto)) as Fr__res__10.
  pose proof (Hfr_x __res__11 ltac:(simpl; tauto)) as Fr__res__11.
  pose proof (Hfr_x __res__12 ltac:(simpl; tauto)) as Fr__res__12.
  unfold HdBase.TLH in HL; unfold HdBase.RPH, EXT, LY, g2_regions in Hm;
    cbn [app lit_regions map km_tab lits2 l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21
         y_parser y_scheme y_auth y_host y_uhost y_uport y_nhost y_port y_1 y_2 y_3 y_4 y_5 y_6 y_7 y_8 y_9 y_10 y_11 y_12] in Hm.
  destruct Hw as (?Hw1 & ?Hw2 & ?Hw3 & ?Hw4 & ?Hw5 & ?Hw6 & ?Hw7 & ?Hw8 & ?Hw9).
  pose proof Hbuf as [?Hb1 ?Hb2]. pose proof Hom as (?Ho1 & ?Ho2 & ?Ho3). unfold nb in *.
  destruct Hmeth as (mt & Emt & Hmt). destruct Hup as (U1 & U2 & U3 & U4).
  unfold slc, ist_v in Hm; rewrite Emt in Hm; cbn [methc app] in Hm.
  unfold lstep. cbv [sgn bat].
  lrun2.
  all: try (lazymatch goal with |- reaches (State _ (Scall (Some _t'122) _ _) _ _ _ _) _ => call_vconn_host; lrun2 end).
  all: try vnull_contra.
  all: try (host_load; lrun2).
  all: try (lazymatch goal with |- reaches (State _ (Sgoto _) _ _ _ _) _ => idtac end; apply reaches_now; lf_close Hk).
  all: try tail_close.
  all: try (lazymatch goal with |- reaches (State _ (Ssequence (Sset _state (Econst_int (Int.repr 27) _)) _) _ _ _ _) _ =>
    lazymatch goal with |- reaches ?S _ => let SS := fresh "SS" in set (SS := S); lf_norm; subst SS end;
    apply reaches_now; exact I end).
  all: add_close.
Qed.

End LF.
