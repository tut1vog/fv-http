(** * [http_msg_complete_header]: the whole block, from the label to the next one *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach MachH MachC Lbl RqBase HdBase Sep2 HdCBase DW SetHdr Find HdC.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Ltac post_w16 Hm Hs Hu :=
  lazymatch type of Hm with minv ?m0 ?fpw ?R _ =>
  lazymatch type of Hu with Mem.unchanged_on (fun b o => ~ m_footprint (seps ?W) b o) _ _ =>
  lazymatch type of Hs with _ |= seps ?W' =>
    let F := rm_all W R in 
    let Hp := fresh "Hp" in
    assert (Hp : Permutation R (W ++ [] ++ F)) by (cbn [app]; perm_solve);
    let Hm' := fresh "Hn" in
    let Hq1 := fresh "Hq" in
    assert (Hq1 : fp_eqv W W') by
      (apply fp_eqv_cons; [apply fp_mb; match goal with H : length (cmv ?c) = 16%nat |- context [length (cmv ?c)] => rewrite H; reflexivity end|]; apply fp_eqv_nil);
    let Hq2 := fresh "Hq" in assert (Hq2 : forall b o, m_footprint (seps W) b o -> Mem.valid_block m0 b -> fpw b o) by (fpw_tac);
    pose proof (minv_call_w _ _ _ _ _ W [] W' F Hm Hp Hs Hq1 Hu Hq2) as Hm'; clear Hq1 Hq2;
    clear Hp Hm Hs Hu; cbn [app] in Hm'; rename Hm' into Hm
  end end end.

(** [istfind(n, '_')] into [__res__18/19]. *)
Ltac call_istfind :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _istfind _) [Eaddrof (Evar ?rid _) _; Evar ?nid _; Econst_int _ _]) _ _ ?le ?mm) _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  lazymatch R with context [mb ?pr (bf rid) 0 (cmv ?cr)] =>
  lazymatch goal with Hc : length (cmv cr) = 16%nat |- _ =>
  lazymatch R with context [mb ?pn (bf nid) 0 (cmv ?cn)] =>
  lazymatch cn with [(Mptr, Vptr ?bs (Ptrofs.repr ?vo)); (Mint64, Vlong (Int64.repr ?l))] =>
  lazymatch R with context [mb ?q bs ?bo (map Byte ?X)] =>
  let a := off_of vo bo in
  let kk := cgoal tt in
  let Hf := fresh "Hf" in
  pose proof (istfind_call kk mm pr (bf rid) 0 cr pn (bf nid) 0 bs bo q X a l I ltac:(solve_perm) Hc
                ltac:(exists 0; reflexivity) ltac:(exists 0; reflexivity) ltac:(split; [lia|split; lia])
                ltac:(change (istc bs (bo + a) l) with cn; pre_seps Hm)) as Hf;
  eapply r_call_spec with (fd := Internal f_istfind);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form2; exact Hf
  | clear Hf; let v := fresh "v" in let m' := fresh "m" in let Hs := fresh "Hs" in let Hu := fresh "Hu" in
    let le' := fresh "le" in let HL' := fresh "HL" in let po := fresh "po" in
    intros v m' [[po Hs] Hu] le' HL'; cbn [opt_upd] in HL'; clear HL;
    lazymatch type of Hs with context [istc ?b1 ?o1 ?n1] =>
      change (istc b1 o1 n1) with ([(Mptr, Vptr b1 (Ptrofs.repr o1)); (Mint64, Vlong (Int64.repr n1))] : list cell) in Hs end;
    post_w16 Hm Hs Hu ]
  end end end end end end.

(** [istlen(__res__N)]. *)
Ltac call_istlen :=
  lazymatch goal with Hm : minv _ _ ?R ?mm, HL : temps ?le _
      |- reaches (State _ (Scall _ (Evar _istlen _) [Evar ?rid _]) _ _ ?le ?mm) _ =>
  let bf := lazymatch R with context [mb _ (?bfun _sl) _ _] => bfun end in
  let r := find_mb R constr:(bf rid) O in
  lazymatch r with (?n, mb ?pr _ _ (cmv [(Mptr, ?vp); (Mint64, Vlong ?ln)])) =>
  eapply r_call_spec with (fd := Internal f_istlen);
  [ exact HL | reflexivity | ev | evlist | | vm_compute; reflexivity | reflexivity | ];
  [ apply call_form; eapply (istlen_spec _ mm (bf rid) 0 pr vp ln);
    [ exact I | exact (seps_nth _ _ n _ (minv_seps _ _ _ _ Hm) eq_refl) | exists 0; reflexivity | exact I ]
  | let v := fresh "v" in let m' := fresh "m" in let Hu := fresh "Hu" in let le' := fresh "le" in let HL' := fresh "HL" in
    intros v m' [-> Hu] le' HL'; cbn [opt_upd] in HL'; norm_temps HL';
    let Hm' := fresh "Hm" in pose proof (minv_ro _ _ _ _ _ Hm Hu) as Hm'; clear Hm Hu HL ]
  end end.

(** How [hcomplete] goes on from the block's result. *)
Definition dfin (sk np nl : Z) (r : dres) : hlbl * hs * list byte :=
  match r with
  | DOut L s' x' => (L, s', x')
  | DSkip s' x' => let '(L, s'') := htail sk x' s' in (L, s'', x')
  | DAdd s' x' (vp, vl) =>
      let s'' := hadd s' (np, nl, vp, vl) in
      let '(L, s3) := htail sk x' s'' in (L, s3, x')
  end.

Lemma hcomplete_dfin cc sk rules h1st hnum x s :
  hcomplete cc sk rules h1st hnum x s =
  (let sov := trim1 sk x (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) in
   let eol := trim2 sk x (Z.to_nat (heol s - sov)) (heol s) sov in
   let s := hset_sov (hset_eol s eol) sov in
   if Int.unsigned hnum <=? hhc s then (HFull, hset_st s 24, x)
   else dfin sk (sk + hsol s) (hcol s - hsol s) (hbody cc rules h1st x s (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov))).
Proof. reflexivity. Qed.

(** The block leaves [ptr] and [state] alone unless it jumps out. *)
Definition rinv (s : hs) (r : dres) : Prop :=
  match r with
  | DSkip s' _ | DAdd s' _ _ => hpi s' = hpi s /\ hst s' = hst s
  | DOut _ _ _ => True
  end.

Lemma hchain_rinv cc rules h1st x s np nl vp vl : rinv s (hchain cc rules h1st x s np nl vp vl).
Proof.
  unfold hchain, hharden. cbv zeta.
  repeat (first [ progress cbn [rinv hpi hst hset_fl hset_hd hset_len hset_idx hset_pi hset_st fst snd]
                | match goal with |- context [if ?c then _ else _] => destruct c end
                | match goal with |- context [match ?p with (_, _) => _ end] =>
                    lazymatch p with
                    | context [match _ with _ => _ end] => fail
                    | _ => destruct p end end ]); auto.
Qed.

Lemma i64_eq_zero u : 0 <= u <= Int64.max_unsigned -> Int64.eq (Int64.repr u) Int64.zero = (u =? 0).
Proof.
  intros H. unfold Int64.eq. rewrite Int64.unsigned_repr by exact H. change (Int64.unsigned Int64.zero) with 0.
  destruct (zeq u 0), (Z.eqb_spec u 0); auto; lia.
Qed.

Lemma has_us_ufind n : has_us_b n = negb (ufind 95 n =? 0).
Proof. rewrite ufind_us, negb_involutive. reflexivity. Qed.

(** The model's [hbody], read off the facts the run left in the context. *)
Ltac hb_simpl :=
  unfold hbody, hharden, iand; rewrite ?has_us_ufind;
  cbn [hsol hcol hfound hfixed hflags hset_sov hset_eol];
  repeat match goal with H : negb (Int64.eq (Int64.repr (ufind ?c ?n)) Int64.zero) = ?b |- _ =>
    rewrite i64_eq_zero in H;
    [| pose proof (ufind_range c n); unfold sub in *; rewrite ?length_firstn, ?length_skipn in *;
       change Int64.max_unsigned with 18446744073709551615; change Int.max_signed with 2147483647 in *; lia ] end;
  repeat match goal with H : ?a = ?b |- context [?a] =>
    lazymatch b with true => rewrite H | false => rewrite H | (_, _) => rewrite H end end;
  cbn [negb andb orb fst snd].

Ltac cc_tac := cbn [call_cont]; first [reflexivity | assumption | apply call_cont_is; assumption].

Ltac at_r3 := lazymatch goal with
  | |- reaches (State _ (Ssequence (Ssequence (Ssequence (Ssequence (Sset _t'231 _) _) _) _) _) _ _ _ _) _ => idtac
  | |- reaches (State _ Sbreak (Kloop1 dw_body _ _) _ _ _) _ => idtac
  | |- reaches (State _ Sskip (Kloop1 dw_body _ _) _ _ _) _ => idtac end.
Ltac run_pre := repeat (first [at_r3; fail 1 | step | hcall | call_istfind | call_istlen | split_ifd2]).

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
Hypothesis Hst29 : Int.eq h_state (Int.repr 29) = false.
Hypothesis Hr64 : iand rules 64 = false.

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
  WFH s /\ 0 <= hsol s <= hcol s /\ hcol s <= hsov s <= heol s /\ 1 <= heol s /\ sk + heol s <= hpi s /\
  Z.of_nat (length (hl s)) = hhc s /\ hidx s < hhc s /\
  (forall i np nl hp hln, nth_error (hl s) i = Some (np, nl, hp, hln) -> vok x hp hln).

Definition POSTC (r : hlbl * hs * list byte) (S : state) : Prop :=
  match r with
  | (HUnsup, _, _) => True
  | (L', s', X') => length X' = length x /\ exists le' m', atl (hlbl_id L') S le' m' /\ RELC X' s' le' m'
  end.

Local Notation CPOSTx := (CPOST kc bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0 Rx).
Local Notation chain := (chain_ok kc bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0 cc Rx
  Hkc Hbuf Hom Hfp_h1m Hfp_hdng Hfp_buf Hfp_hdr Hhb Hho Hhob Hhn Hxlen Hpbuf Hfr_x Hte Hcl Hconn Hupg Hauth Hst29 Hr64).

(** After the [do { } while (0)]: [sol = ptr - start] and the next line. *)
Lemma after_ok X s c k le m :
  call_cont k = kc -> nb X = nb x -> 0 <= sk <= hpi s -> hpi s < nb X -> 0 <= hst s <= 30 ->
  lxok c -> RELHx (EXT bf c ++ g2_regions ++ Rx) X s le m ->
  reaches (State fmain Sskip (Kseq ch_tail k) e le m) (POSTC (let '(L, s') := htail sk X s in (L, s', X))).
Proof.
  intros Hk Hn Hp1 Hp2 Hst Hlx HR.
  apply r_skip_seq.
  eapply reaches_mono.
  - eapply (tail_ok kc bf m0 fpw (EXT bf c ++ g2_regions ++ Rx) bb so X); try eassumption.
    + rewrite Hn; exact Hbuf.
    + rewrite Hn; exact Hxlen.
  - intros S' HP. destruct (htail sk X s) as [L s'] eqn:E. unfold POSTH in HP. unfold POSTC.
    assert (Hl : length X = length x) by (unfold nb in Hn; lia).
    destruct L; try exact I;
      (split; [exact Hl|]; destruct HP as (le' & m' & Hat & HR'); exists le', m'; split; [exact Hat|exists c; split; assumption]).
Qed.

Lemma dfin_ok k S np nl r s0 :
  call_cont k = kc -> 0 <= sk <= hpi s0 -> hpi s0 < nb x -> 0 <= hst s0 <= 30 -> rinv s0 r ->
  reaches S (CPOSTx (Kseq ch_tail k) np nl r) -> reaches S (POSTC (dfin sk np nl r)).
Proof.
  intros Hk Hp1 Hp2 Hst Hr HS. eapply reaches_trans; [exact HS|]. intros S' HP.
  destruct r as [s' X | s' X [vp vl] | L s' X]; cbn [rinv] in Hr; cbn [CPOST dfin] in HP |- *.
  - destruct HP as (Hn & le' & m' & -> & c & Hlx & HR). destruct Hr as [Hr1 Hr2].
    eapply after_ok; try eassumption; rewrite ?Hr1, ?Hr2, ?Hn; lia.
  - destruct HP as (Hn & le' & m' & -> & c & Hlx & HR). destruct Hr as [Hr1 Hr2].
    eapply after_ok; try eassumption; cbn [hpi hst hadd]; rewrite ?Hr1, ?Hr2, ?Hn; lia.
  - apply reaches_now. destruct L; try exact I;
      (destruct HP as (Hn & HP); split; [unfold nb in Hn; lia | exact HP]).
Qed.

Lemma step_complete s S le m :
  atl (hlbl_id Complete) S le m -> WFC s -> RELC x s le m ->
  reaches S (POSTC (hcomplete cc sk rules h_state hnum x s)).
Proof.
  intros Hat (Hw & Hc1 & Hc2 & Hc3 & Hc4 & Hc5 & Hc6 & Hc7) (c & Hlx & HL & c26 & ht & Hm & Hc26 & Hht).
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
  rewrite hcomplete_dfin.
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
  lazymatch goal with |- reaches (State _ (Sloop ?b _) _ _ _ _) _ => change b with dw_body end.
  step. unfold dw_body at 1.
  step. step.
  assert (Ehc : Int.ltu (Int.repr (hhc s)) hnum = (hhc s <? Int.unsigned hnum)).
  { unfold Int.ltu. rewrite Int.unsigned_repr by (pose proof (Int.unsigned_range hnum); unfold Int.max_unsigned, Int.max_signed in *; lia).
    destruct (zlt (hhc s) (Int.unsigned hnum)), (Z.ltb_spec (hhc s) (Int.unsigned hnum)); auto; lia. }
  rewrite Ehc. clear Ehc.
  destruct (Z.ltb_spec (hhc s) (Int.unsigned hnum)) as [Hlt|Hge]; cbn [negb].
  all: cbn [hhc hset_sov hset_eol].
  2: { rewrite (proj2 (Z.leb_le _ _) Hge). repeat step.
       lazymatch goal with |- reaches _ (POSTC (HFull, ?s', x)) => change (HFull, s', x) with (dfin sk 0 0 (DOut HFull s' x)) end.
       eapply (dfin_ok kc _ _ _ _ s); [apply call_cont_is; exact Hkc | lia | unfold nb in *; lia | lia | exact I | ].
       unfold CPOST; cbv beta iota. fin_exit. }
  rewrite (proj2 (Z.leb_gt _ _) Hlt).
  run_pre.
  all: hb_simpl.
  all: try (match goal with H : negb (Int.eq h_state _) = false |- _ => rewrite Hst29 in H; cbn in H; discriminate H end).
  all: try (match goal with H : negb false = false |- _ => cbn in H; discriminate H end).
  1: { apply r_break_loop1.
       lazymatch goal with |- reaches (State _ _ (Kseq _ ?kk) _ _ _) _ => eapply (dfin_ok kk _ _ _ _ (hset_sov (hset_eol s eol) sov)) end;
         [ cc_tac | cbn; lia | cbn; unfold nb; lia | cbn; lia | cbn; auto | ]. unfold CPOST; cbv beta iota. fin_exit. }
  all: lazymatch goal with |- reaches (State _ _ (Kloop1 _ _ (Kseq _ ?kk)) _ _ _) (POSTC (dfin _ ?np ?nl (hchain _ _ _ _ ?s0 _ _ _ _))) =>
         eapply (dfin_ok kk _ np nl _ s0); [cc_tac | cbn; lia | cbn; unfold nb; lia | cbn; lia | apply hchain_rinv | ] end.
  all: lazymatch goal with |- reaches (State _ _ _ _ ?le ?mm) ?PP =>
  lazymatch PP with context [hchain _ _ _ _ ?s0 _ _ _ _] =>
  lazymatch goal with Hm : minv _ _ ?R mm |- _ =>
  let cn := get_cells R constr:(bf _n) in let cv := get_cells R constr:(bf _v) in
  let cbl := get_cells R constr:(bf _body_len) in
  let c13 := get_cells R constr:(bf __res__13) in let c14 := get_cells R constr:(bf __res__14) in
  let c15 := get_cells R constr:(bf __res__15) in let c16 := get_cells R constr:(bf __res__16) in
  let c17 := get_cells R constr:(bf __res__17) in let c18 := get_cells R constr:(bf __res__18) in
  let c19 := get_cells R constr:(bf __res__19) in let c20 := get_cells R constr:(bf __res__20) in
  let c21 := get_cells R constr:(bf __res__21) in let c26 := get_cells R constr:(bf __res__26) in
  let ht := lazymatch R with context [mb _ _ _ (cmv (HdBase.hdrs_c _ _ _) ++ ?ht)] => ht end in
  eapply (chain s0 (mkLx cn cv cbl c13 c14 c15 c16 c17 c18 c19 c20 c21) c26 ht le mm) end end end.
  all: first
    [ cc_tac
    | (unfold lxok; cbn [l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21];
       repeat split; first [reflexivity | assumption | eexists; reflexivity])
    | reflexivity
    | (unfold vok; unfold nb in *; lia)
    | (hs_simpl; lia)
    | (hs_simpl; assumption)
    | (unfold HdBase.TLH; hs_simpl; stemps)
    | (unfold HdBase.RPH, EXT, g2_regions; hs_simpl;
       cbn [app lit_regions map km_tab lits2 l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21];
       eapply minv_perm; [|eassumption]; perm_solve_u)
    ].
Qed.

End HC.
