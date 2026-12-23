(** * [h1_headers_to_hdr_list]: from the request line to [return]

    [body_ok]: from any request-line label, the code runs the request
    line, the header section and [http_msg_last_lf], and then returns
    through one of the four exits ([Epi]).  [WRES] is what the run gives
    ([FErr] for [http_msg_ood], [http_msg_invalid], [http_output_full];
    [FDone] for the [return h1m->next] after the [switch]; [FNone] when
    the run takes a path the proofs do not follow, or runs out of fuel),
    and [FPOST] what the caller sees after the return: the value, [h1m]
    as written, [*slp] as copied, and every region that is not a local
    (for [FDone], with the header table). *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach Lbl RqBase RqA RqB RqC RqRun MachH HdBase HdA
  MachC HdCBase SetHdr Find HdC HdC2 UriM UriFn UriFn2 MachL Locs LastBase LastTac LastHost LastLf HdRunM HdRun H1Run Epi.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Inductive fres :=
| FErr (rv : int) (st p : Z) (fl : int) (cl bl : int64) (err : bool) (l : sls)
| FDone (st p : Z) (fl : int) (cl bl : int64) (sk : Z) (tbl : list ent) (l : sls)
| FNone.

Definition lres_f (l : sls) (sk : Z) (r : lres) : fres :=
  match r with
  | LOut HOod s => FErr Int.zero (hst s) (hpi s) (hflags s) (hcl s) (hbl s) false l
  | LOut HInvalid s => FErr Int.mone (hst s) (hpi s) (hflags s) (hcl s) (hbl s) true l
  | LOut HFull s => FErr (Int.repr (-2)) (hst s) (hpi s) (hflags s) (hcl s) (hbl s) true l
  | LDone st s tbl => FDone st (hpi s) (hflags s) (hcl s) (hbl s) sk tbl l
  | _ => FNone
  end.

Definition hres_f (l : sls) (r : hlbl * hs * list byte) : fres :=
  match r with
  | (HOod, s, _) => FErr Int.zero (hst s) (hpi s) (hflags s) (hcl s) (hbl s) false l
  | (HInvalid, s, _) => FErr Int.mone (hst s) (hpi s) (hflags s) (hcl s) (hbl s) true l
  | (HFull, s, _) => FErr (Int.repr (-2)) (hst s) (hpi s) (hflags s) (hcl s) (hbl s) true l
  | _ => FNone
  end.

Definition rq_res (h_cl h_bl : int64) (L : lbl) (s : rq) : fres :=
  match L with
  | Ood => FErr Int.zero (st s) (pi s) (flags s) h_cl h_bl false (sl s)
  | Invalid => FErr Int.mone (st s) (pi s) (flags s) h_cl h_bl true (sl s)
  | Full => FErr (Int.repr (-2)) (st s) (pi s) (flags s) h_cl h_bl true (sl s)
  | _ => FNone
  end.

(** The whole run: [n1] and [n2] bound the transitions of the request
    line and of the header section. *)
Definition WRES (x : list byte) (hnum : int) (h_state : int) (h_cl h_bl : int64) (rules : int) (cc : ccs)
    (n1 n2 : nat) (L : lbl) (s : rq) : fres :=
  let (L1, s1) := mrun x hnum rules n1 L s in
  match L1 with
  | HdrFirst =>
      match hrun hnum h_state rules (sk s1) cc n2 HdrFirst' x (hs_of h_cl h_bl s1) with
      | (LastLf', s', X') => lres_f (sl s1) (sk s1) (lstep cc rules hnum (sl s1) X' s')
      | r => hres_f (sl s1) r
      end
  | LastLf => lres_f (sl s1) (sk s1) (lstep cc rules hnum (sl s1) x (hs_of h_cl h_bl s1))
  | _ => rq_res h_cl h_bl L1 s1
  end.

(** What the buffer holds after the run: the values of Connection and
    Upgrade are rewritten in place. *)
Definition WX (x : list byte) (hnum : int) (h_state : int) (h_cl h_bl : int64) (rules : int) (cc : ccs)
    (n1 n2 : nat) (L : lbl) (s : rq) : list byte :=
  let (L1, s1) := mrun x hnum rules n1 L s in
  match L1 with
  | HdrFirst => snd (hrun hnum h_state rules (sk s1) cc n2 HdrFirst' x (hs_of h_cl h_bl s1))
  | _ => x
  end.

Lemma slc_len bb so l : length (cmv (RqBase.slc bb so l)) = 56%nat.
Proof. unfold RqBase.slc, ist_v, methc. rewrite cmv_length. destruct (meth l); reflexivity. Qed.

Section M.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (slp : option (block * Z)) (csl : list cell) (Rc : list massert).
Variables (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int) (h_cl h_bl : int64).
Variable rules : int.
Variables (hb : block) (ho : Z) (ht0 : list memval).
Variable cc : ccs.
Variables (c : lx) (yc : ly).
Hypothesis Hlx : lxok c.
Hypothesis Hly : lyok yc.
Hypothesis Hht0 : Z.of_nat (length ht0) = 32 * Int.unsigned hnum.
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
Hypothesis Hx0 : (0 < length x)%nat.
Hypothesis Hpbuf : perm_order pbuf Writable.
Hypothesis Hte : te_ok cc.
Hypothesis Hcl : cl_ok cc.
Hypothesis Hconn : conn_ok cc.
Hypothesis Hupg : upg_ok cc.
Hypothesis Hauth : auth_ok cc.
Hypothesis Hwf : ccs_wf cc.
Hypothesis Hst29 : Int.eq h_state (Int.repr 29) = false.
Hypothesis Hr64 : iand rules 64 = false.
(** The exits. *)
Hypothesis Hslp : match slp with
                  | None => True
                  | Some (b, o) => 0 <= o /\ o + 56 < Ptrofs.modulus /\ (8 | o) /\ (forall o', o <= o' < o + 56 -> fpw b o') /\
                                   length (cmv csl) = 56%nat
                  end.
Hypothesis Hfr : forall id ty, In (id, ty) (fn_vars fmain) -> ~ Mem.valid_block m0 (bf id).
Hypothesis Hnd : NoDup (map blk3 (blocks_of_env ge (env_of bf))).
Hypothesis Hlu : forall id n, In (id, n) LOCSU -> lin bf Rc id n.
Hypothesis Hbm : Mem.valid_block m0 bm.
Hypothesis Hbs : match slp with None => True | Some (b, _) => Mem.valid_block m0 b end.

Local Notation e := (env_of bf).
Local Notation vslp := (vslp_of slp).
Local Notation Ry := (slpR slp csl ++ Rc).
Local Notation Rx := (LY bf yc ++ Ry).
Local Notation vhdr := (Vptr hb (Ptrofs.repr ho)).
Local Notation RQO := (RQO bf hb ho ht0 c yc Ry).
Local Notation RELQ := (RqBase.REL bf m0 fpw RQO bb so x pbuf vhdr vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules).
Local Notation EPOST := (EPOST kc bf m0 fpw bm om slp Rc).

Lemma Hfr_sl : ~ Mem.valid_block m0 (bf _sl).
Proof. apply (Hfr _sl (Tunion _h1_sl noattr)). cbn; tauto. Qed.
Lemma Hfr_26 : ~ Mem.valid_block m0 (bf __res__26).
Proof. apply (Hfr __res__26 (Tstruct _ist noattr)). cbn; tauto. Qed.
Lemma Hfr_x : forall id, In id [_n; _v; _body_len; __res__13; __res__14; __res__15; __res__16; __res__17;
                               __res__18; __res__19; __res__20; __res__21] -> ~ Mem.valid_block m0 (bf id).
Proof.
  intros id H. cbn [In] in H.
  repeat (destruct H as [<- | H]; [eapply Hfr; cbn; repeat (first [left; reflexivity | right]) |]). destruct H.
Qed.
Lemma Hfr_y : forall id, In id [_parser; _scheme; _authority; _host__1; _uri_host; _uri_port; _new_host; _port;
                               __res__1; __res__2; __res__3; __res__4; __res__5; __res__6; __res__7; __res__8;
                               __res__9; __res__10; __res__11; __res__12] -> ~ Mem.valid_block m0 (bf id).
Proof.
  intros id H. cbn [In] in H.
  repeat (destruct H as [<- | H]; [eapply Hfr; cbn; repeat (first [left; reflexivity | right]) |]). destruct H.
Qed.

(** [X] is what the buffer holds at the return. *)
Definition FPOST (X : list byte) (r : fres) (S : state) : Prop :=
  match r with
  | FNone => True
  | FErr rv st p fl cl bl err l =>
      exists R, In (mb pbuf bb so (map Byte X)) R /\ EPOST rv (h1x (Int.repr st) fl cl bl (Int.repr p) h_ec (if err then Int.repr p else Int.repr (-2))
                            (if err then Int.repr st else h_es)) (RqBase.slc bb so l) R S
  | FDone st p fl cl bl sk tbl l =>
      exists R ht, In (mb pbuf bb so (map Byte X)) R /\ EPOST (Int.repr p) (h1x (Int.repr st) fl cl bl (Int.repr p) h_ec (Int.repr (-2)) h_es) (RqBase.slc bb so l)
                         (mb Writable hb ho (cmv (tbl_c bb so sk tbl) ++ ht) :: R) S
  end.

Ltac in_any := intros ?a ?Ha; repeat (first [rewrite in_app_iff | progress cbn [In]]); tauto.

Ltac epi_call lem :=
  eapply reaches_mono;
  [ eapply (lem kc bf m0 fpw bb so bm om slp csl Rc Hkc Hom Hfp_h1m Hslp Hfr Hnd Hlu Hbm Hbs)
  | let S' := fresh "S'" in let HP := fresh "HP" in intros S' HP; eexists; split; [|exact HP] ].

Ltac in_buf := first [assumption | lazymatch goal with |- In _ ?R => unfold R; keep_tac end].

Ltac mk_atl :=
  lazymatch goal with Hk : call_cont ?k = ?kc |- atl _ _ ?l (State _ _ ?k _ _ _) _ _ =>
    let r := find_label_syn l kc in
    lazymatch r with Some (?s1, ?k1) =>
      let E2 := fresh in assert (E2 : find_label l (fn_body fmain) kc = Some (s1, k1)) by (vm_compute; reflexivity);
      exists s1, k1; split; [exact E2 | right; eexists; split; [exact Hk | reflexivity]] end end.

(** ** The exits of the request line *)
Lemma exit_rq L s S :
  (L = Ood \/ L = Invalid \/ L = Full) -> INV2 x L s ->
  RqBase.POST kc bf m0 fpw RQO bb so x pbuf vhdr vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules (L, s) S ->
  reaches S (FPOST x (rq_res h_cl h_bl L s)).
Proof.
  intros HL HI HP. pose proof Hbuf as [Hb1 Hb2]. unfold nb in *.
  assert (HP' : exists k' le' m', S = State fmain (Sgoto (lbl_id L)) k' e le' m' /\ call_cont k' = kc /\
                  RqBase.REL bf m0 fpw RQO bb so x pbuf vhdr vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules s le' m')
    by (destruct HL as [-> | [-> | ->]]; exact HP).
  clear HP. destruct HP' as (k' & le' & m' & -> & Hk' & HT & c26 & Hc26 & Hm).
  assert (HI' : 0 <= sk s <= nb x /\ 0 <= pi s <= nb x) by (destruct HL as [-> | [-> | ->]]; exact (proj2 HI)).
  clear HI. destruct HI' as [Hsk Hpi]. unfold nb in *.
  set (R := [mb Freeable (bf __res__26) 0 (cmv c26); mb pbuf bb so (map Byte x);
             mb Writable b_hdng 0 (cmv (hdng_c rules (found s) (fixed s))); mb Readable b_cc 0 cc_mv;
             mb Readable b_km 0 (cmv km_cells)] ++ lit_regions ++ mb Writable hb ho ht0 :: EXT bf c ++ g2_regions ++ LY bf yc).
  assert (Hm2 : minv m0 fpw (mb Freeable (bf _sl) 0 (cmv (RqBase.slc bb so (sl s))) ::
                             mb Writable bm om (cmv (h1x h_state (flags s) h_cl h_bl h_next h_ec (Int.repr (-2)) h_es)) ::
                             R ++ Ry) m').
  { eapply minv_perm; [|exact Hm]. unfold RP, RQO, R. cbn [app]. rewrite <- !app_assoc. cbn [app].
    apply perm_skip. apply Permutation_sym.
    change (mb Writable bm om (cmv (h1x h_state (flags s) h_cl h_bl h_next h_ec (Int.repr (-2)) h_es)))
      with (mb Writable bm om (cmv (h1c h_state h_next h_ec h_es h_cl h_bl (flags s)))).
    apply (Permutation_middle [_; _] _ _). }
  assert (Hloc : locs bf R).
  { eapply locs_of; [exact Hlx | exact Hly | exact Hc26 | unfold R; left; reflexivity | |];
      intros a Ha; unfold R; apply in_or_app; right; apply in_or_app; right; right; apply in_or_app;
      [left; exact Ha | right; apply in_or_app; right; exact Ha]. }
  assert (HT' : temps le' (TLE bb so bm om slp (sk s) (pi s) (st s))) by (unfold TLE; unfold TL in HT; solve_temps HT).
  destruct HL as [-> | [-> | ->]]; cbn [rq_res FPOST].
  - epi_call epi_ood; [mk_atl | exact HT' | exact Hm2 | exact Hloc | apply slc_len | lia.. | in_buf].
  - epi_call epi_invalid; [mk_atl | exact HT' | exact Hm2 | exact Hloc | apply slc_len | lia.. | in_buf].
  - epi_call epi_full; [mk_atl | exact HT' | exact Hm2 | exact Hloc | apply slc_len | lia.. | in_buf].
Qed.

(** ** The exits of the header section *)
Lemma exit_hd L s X S le m sk1 sl1 c' :
  (L = HOod \/ L = HInvalid \/ L = HFull) -> length X = length x -> 0 <= hpi s <= nb x -> 0 <= sk1 <= nb x -> lxok c' ->
  atl kc bf (hlbl_id L) S le m ->
  HdBase.RELH bf m0 fpw (EXT bf c' ++ g2_regions ++ Rx) bb so X pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules
    sk1 sl1 s le m ->
  reaches S (FPOST X (hres_f sl1 (L, s, X))).
Proof.
  intros HL Hn Hpi Hsk Hlx' Hat (HT & c26 & ht & Hm & Hc26 & Hht). pose proof Hbuf as [Hb1 Hb2]. unfold nb in *.
  set (R := [mb Freeable (bf __res__26) 0 (cmv c26); mb pbuf bb so (map Byte X);
             mb Writable b_hdng 0 (cmv (hdng_c rules (hfound s) (hfixed s))); mb Readable b_cc 0 cc_mv;
             mb Readable b_km 0 (cmv km_cells); mb Writable hb ho (cmv (hdrs_c bb so (hl s)) ++ ht)] ++
            lit_regions ++ EXT bf c' ++ g2_regions ++ LY bf yc).
  assert (Hm2 : minv m0 fpw (mb Freeable (bf _sl) 0 (cmv (RqBase.slc bb so sl1)) ::
                             mb Writable bm om (cmv (h1x h_state (hflags s) (hcl s) (hbl s) h_next h_ec (Int.repr (-2)) h_es)) ::
                             R ++ Ry) m).
  { eapply minv_perm; [|exact Hm]. unfold RPH, R. cbn [app]. rewrite <- !app_assoc. cbn [app].
    apply perm_skip. apply Permutation_sym.
    change (mb Writable bm om (cmv (h1x h_state (hflags s) (hcl s) (hbl s) h_next h_ec (Int.repr (-2)) h_es)))
      with (mb Writable bm om (cmv (h1cH h_state h_next h_ec h_es (hflags s) (hcl s) (hbl s)))).
    apply (Permutation_middle [_; _] _ _). }
  assert (Hloc : locs bf R).
  { eapply locs_of; [exact Hlx' | exact Hly | exact Hc26 | unfold R; left; reflexivity | |];
      intros a Ha; unfold R; apply in_or_app; right; apply in_or_app; right; apply in_or_app;
      [left; exact Ha | right; apply in_or_app; right; exact Ha]. }
  assert (HT' : temps le (TLE bb so bm om slp sk1 (hpi s) (hst s))) by (unfold TLE; unfold TLH in HT; solve_temps HT).
  destruct HL as [-> | [-> | ->]]; cbn [hres_f FPOST].
  - epi_call epi_ood; [exact Hat | exact HT' | exact Hm2 | exact Hloc | apply slc_len | lia.. | in_buf].
  - epi_call epi_invalid; [exact Hat | exact HT' | exact Hm2 | exact Hloc | apply slc_len | lia.. | in_buf].
  - epi_call epi_full; [exact Hat | exact HT' | exact Hm2 | exact Hloc | apply slc_len | lia.. | in_buf].
Qed.

(** ** The exits of [http_msg_last_lf] *)
Lemma exit_lf X r S sk1 sl1 :
  0 <= sk1 <= nb x ->
  match r with LOut _ s' | LDone _ s' _ => 0 <= hpi s' <= nb x | LUnsup => True end ->
  LastBase.POSTL kc bf m0 fpw bb so vslp bm om h_state h_next h_ec h_es hb ho sk1 sl1 Ry (mb pbuf bb so (map Byte X)) (lf_k kc) r S ->
  reaches S (FPOST X (lres_f sl1 sk1 r)).
Proof.
  intros Hsk Hpi HP. pose proof Hbuf as [Hb1 Hb2]. unfold nb in *.
  destruct r as [L s' | | st s' tbl]; cbn [LastBase.POSTL] in HP.
  - destruct HP as (le' & m' & Hat & HT & R & Hm & Hloc & Hbf).
    destruct L; cbn [lres_f FPOST]; try (apply reaches_now; exact I).
    + epi_call epi_ood; [exact Hat | exact HT | exact Hm | exact Hloc | apply slc_len | lia.. | in_buf].
    + epi_call epi_invalid; [exact Hat | exact HT | exact Hm | exact Hloc | apply slc_len | lia.. | in_buf].
    + epi_call epi_full; [exact Hat | exact HT | exact Hm | exact Hloc | apply slc_len | lia.. | in_buf].
  - apply reaches_now; exact I.
  - destruct HP as (le' & m' & -> & HT & R & ht & Hm & Hloc & Hbf). cbn [lres_f FPOST].
    eapply reaches_mono;
      [ eapply (epi_done kc bf m0 fpw bb so bm om slp csl Rc Hkc Hom Hfp_h1m Hslp Hfr Hnd Hlu Hbm Hbs)
      | intros S' HP; exists R, ht; split; [exact Hbf | exact HP] ];
      [exact HT | exact Hm | apply locs_cons, Hloc | apply slc_len | cbn [hpi hset_st] in *; lia..].
Qed.

(** ** The whole body *)
Theorem body_ok n1 n2 L s k le m :
  call_cont k = kc -> INV x L s -> INV2 x L s -> RELQ s le m ->
  reaches (State fmain (Sgoto (lbl_id L)) k e le m) (FPOST (WX x hnum h_state h_cl h_bl rules cc n1 n2 L s) (WRES x hnum h_state h_cl h_bl rules cc n1 n2 L s)).
Proof.
  intros Hk HI H2 HR. pose proof Hbuf as [Hb1 Hb2].
  pose proof (mrun_inv x hnum rules n1 L s HI H2) as H2'. cbv zeta in H2'.
  eapply reaches_trans;
    [ eapply (rq_hdrs_ok kc bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules hb ho ht0 cc c yc Ry)
        with (n1 := n1) (n2 := n2);
      first [eassumption | exact Hfr_sl | exact Hfr_26 | exact Hfr_x | exact Hfr_y] |].
  intros S HP. unfold WPOST in HP. unfold WRES, WX.
  destruct (mrun x hnum rules n1 L s) as [L1 s1]. cbn [fst snd] in H2'.
  destruct L1; try (cbn [rq_res FPOST]; apply reaches_now; exact I).
  - (* [http_msg_hdr_first] *)
    destruct H2' as (Hc & Hmk & Hu & Hw). unfold WF, nb in Hw, Hu.
    destruct (hrun hnum h_state rules (sk s1) cc n2 HdrFirst' x (hs_of h_cl h_bl s1)) as [[L2 s2] X2].
    destruct L2; cbn [HPOST HdRun.POST] in HP; try (cbn [hres_f FPOST]; apply reaches_now; exact I).
    + destruct HP as ((Hn & HI2) & HP). cbn [HdRunM.HINV] in HI2.
      destruct HI2 as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4). unfold nb in *. rewrite Hn in *.
      eapply exit_lf; [unfold nb; lia | | exact HP].
      assert (Hh : forall np nl hp hln, In (np, nl, hp, hln) (hl s2) -> 0 <= hp <= Z.of_nat (length X2)).
      { intros np nl hp hln Hin. destruct (In_nth_error _ _ Hin) as [i Hi]. destruct (C4 _ _ _ _ _ Hi) as (V1 & V2 & V3).
        lia. }
      destruct (lstep cc rules hnum (sl s1) X2 s2) as [L3 s3 | | st3 s3 tbl3] eqn:El; [| exact I |].
      * pose proof (lstep_pi _ _ _ _ _ _ _ _ El) as Hp. unfold nb; rewrite <- Hn. apply Hp; [rewrite Hn; lia | rewrite Hn; lia | exact Hh].
      * pose proof (lstep_pi2 _ _ _ _ _ _ _ _ _ El) as Hp. unfold nb; rewrite <- Hn. apply Hp; [rewrite Hn; lia | rewrite Hn; lia | exact Hh].
    + destruct HP as (Hn & HI2 & le' & m' & Hat & c' & Hc' & HRel). cbn [HdRunM.HINV] in HI2. rewrite Hn in HI2.
      eapply exit_hd with (sk1 := sk s1); [left; reflexivity | exact Hn | unfold nb; lia | unfold nb; lia | exact Hc' | exact Hat | exact HRel].
    + destruct HP as (Hn & HI2 & le' & m' & Hat & c' & Hc' & HRel). cbn [HdRunM.HINV] in HI2. rewrite Hn in HI2.
      eapply exit_hd with (sk1 := sk s1); [right; left; reflexivity | exact Hn | unfold nb; lia | unfold nb; lia | exact Hc' | exact Hat | exact HRel].
    + destruct HP as (Hn & HI2 & le' & m' & Hat & c' & Hc' & HRel). cbn [HdRunM.HINV] in HI2. rewrite Hn in HI2.
      eapply exit_hd with (sk1 := sk s1); [right; right; reflexivity | exact Hn | unfold nb; lia | unfold nb; lia | exact Hc' | exact Hat | exact HRel].
  - (* [http_msg_last_lf]: HTTP/0.9 *)
    destruct H2' as (Hc & Hmk & Hu & Hw). unfold WF, nb in Hw, Hu.
    eapply exit_lf; [unfold nb; lia | | exact HP].
    destruct (lstep cc rules hnum (sl s1) x (hs_of h_cl h_bl s1)) as [L3 s3 | | st3 s3 tbl3] eqn:El; [| exact I |].
    + apply (lstep_pi _ _ _ _ _ _ _ _ El); cbn [hs_of hpi hl]; [lia | lia | intros ? ? ? ? []].
    + apply (lstep_pi2 _ _ _ _ _ _ _ _ _ El); cbn [hs_of hpi hl]; [lia | lia | intros ? ? ? ? []].
  - eapply exit_rq; [left; reflexivity | exact H2' | exact HP].
  - eapply exit_rq; [right; left; reflexivity | exact H2' | exact HP].
  - eapply exit_rq; [right; right; reflexivity | exact H2' | exact HP].
Qed.

End M.
