(** * The exits of [h1_headers_to_hdr_list]

    The four ways out: [http_msg_ood] (returns 0), [http_msg_invalid]
    (-1), [http_output_full] (-2), and the code after the [switch]
    (returns [h1m->next]).  Each one copies [sl] to [*slp] when [slp] is
    not null, writes [h1m->state] and [h1m->next] (and, for the errors,
    [err_state] and [err_pos]), and returns, which frees the 40 locals.

    The locals: [sl] explicitly, the 33 of [LOCSZ] in [R] ([locs bf R]),
    and the six that the supported paths never touch ([LOCSU]) in the
    caller's part [Rk]. *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Lbl Mach MachH RqBase HdBase MachC HdCBase HdC UriM MachL Locs LastBase LastTac.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Definition LOCSU : list (ident * nat) :=
  [(__res, 16%nat); (__res__22, 16%nat); (__res__23, 16%nat); (__res__24, 16%nat); (__res__25, 16%nat);
   (__res__27, 16%nat)].

(** [h1m] at an exit: any contents. *)
Definition h1x (a0 a1 : int) (a2 a3 : int64) (a4 a5 a6 a7 : int) : list cell :=
  [(Mint32, Vint a0); (Mint32, Vint a1); (Mint64, Vlong a2); (Mint64, Vlong a3);
   (Mint32, Vint a4); (Mint32, Vint a5); (Mint32, Vint a6); (Mint32, Vint a7)].

(** Where [*slp] points, if anywhere. *)
Definition vslp_of (slp : option (block * Z)) : val :=
  match slp with None => Vnullptr | Some (b, o) => Vptr b (Ptrofs.repr o) end.
Definition slpR (slp : option (block * Z)) (cs : list cell) : list massert :=
  match slp with None => [] | Some (b, o) => [mb Writable b o (cmv cs)] end.

Definition ALLSZ : list (ident * nat) := (_sl, 56%nat) :: LOCSZ ++ LOCSU.

Lemma bl_in bf b lo hi : In (b, lo, hi) (blocks_of_env ge (env_of bf)) ->
  exists id, b = bf id /\ lo = 0 /\ (exists ty, In (id, ty) (fn_vars f_h1_headers_to_hdr_list)) /\
    In (id, Z.to_nat hi) ALLSZ /\ 0 < hi.
Proof.
  intros H. vm_compute in H.
  repeat (destruct H as [H | H]; [injection H as <- <- <-; eexists; split; [reflexivity|]; split; [reflexivity|];
      split; [eexists; vm_compute; repeat (first [left; reflexivity | right]) |];
      split; [vm_compute; repeat (first [left; reflexivity | right]) | lia] |]).
  destruct H.
Qed.


(** [locs] from where the blocks' regions are. *)
Lemma locs_of bf R c26 c yc :
  lxok c -> lyok yc -> length (cmv c26) = 16%nat ->
  In (mb Freeable (bf __res__26) 0 (cmv c26)) R ->
  (forall a, In a (EXT bf c) -> In a R) -> (forall a, In a (LY bf yc) -> In a R) ->
  locs bf R.
Proof.
  destruct c as [cn cv cbl c13 c14 c15 c16 c17 c18 c19 c20 c21].
  destruct yc as [yp ys ya yh yuh yup ynh ypt y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12].
  intros Hx Hy H26 I26 IE IL.
  destruct Hx as (Ln & Lv & [vbl Ebl] & L13 & L14 & L15 & L16 & L17 & L18 & L19 & L20 & L21). cbn [l_bl] in Ebl. subst cbl.
  destruct Hy as (Yp & Ys & Ya & Yh & Yuh & Yup & Ynh & Ypt & Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12).
  unfold EXT, LY in *.
  cbn [l_n l_v l_bl l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21
       y_parser y_scheme y_auth y_host y_uhost y_uport y_nhost y_port y_1 y_2 y_3 y_4 y_5 y_6 y_7 y_8 y_9 y_10 y_11 y_12] in *.
  intros id n Hi. cbn [LOCSZ In] in Hi.
  repeat (destruct Hi as [Hi | Hi];
    [injection Hi as <- <-; eexists; split;
       [ first [ exact I26 | solve [apply IE; cbn [In]; repeat (first [left; reflexivity | right])]
               | solve [apply IL; cbn [In]; repeat (first [left; reflexivity | right])] ]
       | first [assumption | rewrite cmv_length; reflexivity] ] |]).
  destruct Hi.
Qed.


(** Where [lstep] leaves [ptr] at an exit: in the buffer. *)
Lemma lstep_pi cc rules hnum sl x s L s' :
  lstep cc rules hnum sl x s = LOut L s' ->
  0 <= hpi s < Z.of_nat (length x) -> 0 <= up sl < Z.of_nat (length x) ->
  (forall np nl hp hln, In (np, nl, hp, hln) (hl s) -> 0 <= hp <= Z.of_nat (length x)) ->
  0 <= hpi s' <= Z.of_nat (length x).
Proof.
  intros E Hp Hu Hh.
  assert (Hho : forall s0 ha hln, hidx s0 = hidx s -> hl s0 = hl s ->
                  host_of s0 = Some (ha, hln) -> 0 <= ha <= Z.of_nat (length x)).
  { intros s0 ha hln E1 E2. unfold host_of. rewrite E1, E2. destruct (hidx s =? -1); [discriminate|].
    destruct (nth_in_or_default (Z.to_nat (hidx s)) (hl s) (0, 0, 0, 0)) as [Hin | ->].
    - destruct (nth (Z.to_nat (hidx s)) (hl s) (0, 0, 0, 0)) as [[[np nl] hp] hln'].
      intros [= <- _]. exact (Hh _ _ _ _ Hin).
    - intros [= <- _]. lia. }
  unfold lstep, ladd, ltail, hharden in E.
  repeat (first
    [ discriminate E
    | injection E as _ <-; cbn [hpi hset_pi hset_st hset_hc hset_fl hset_hl hset_hd];
      repeat match goal with H : host_of _ = Some (_, _) |- _ => eapply Hho in H; [|reflexivity|reflexivity] end; lia
    | progress (cbv beta iota zeta in E)
    | match goal with Ex : (_, _) = (?h, _) |- _ => is_var h; injection Ex as <- _ end
    | match goal with Ex : ?t0 = (?h, _) |- _ => is_var h;
        lazymatch t0 with context [match ?t with _ => _ end] => let Ey := fresh "Ey" in destruct t eqn:Ey; cbv beta iota zeta in Ex end end
    | match type of E with context [match ?t with _ => _ end] => let Ex := fresh "Ex" in destruct t eqn:Ex end ]).
Qed.

Lemma lstep_pi2 cc rules hnum sl x s st s' tbl :
  lstep cc rules hnum sl x s = LDone st s' tbl ->
  0 <= hpi s < Z.of_nat (length x) -> 0 <= up sl < Z.of_nat (length x) ->
  (forall np nl hp hln, In (np, nl, hp, hln) (hl s) -> 0 <= hp <= Z.of_nat (length x)) ->
  0 <= hpi s' <= Z.of_nat (length x).
Proof.
  intros E Hp Hu Hh.
  assert (Hho : forall s0 ha hln, hidx s0 = hidx s -> hl s0 = hl s ->
                  host_of s0 = Some (ha, hln) -> 0 <= ha <= Z.of_nat (length x)).
  { intros s0 ha hln E1 E2. unfold host_of. rewrite E1, E2. destruct (hidx s =? -1); [discriminate|].
    destruct (nth_in_or_default (Z.to_nat (hidx s)) (hl s) (0, 0, 0, 0)) as [Hin | ->].
    - destruct (nth (Z.to_nat (hidx s)) (hl s) (0, 0, 0, 0)) as [[[np nl] hp] hln'].
      intros [= <- _]. exact (Hh _ _ _ _ Hin).
    - intros [= <- _]. lia. }
  unfold lstep, ladd, ltail, hharden in E.
  repeat (first
    [ discriminate E
    | injection E as _ <- _; cbn [hpi hset_pi hset_st hset_hc hset_fl hset_hl hset_hd];
      repeat match goal with H : host_of _ = Some (_, _) |- _ => eapply Hho in H; [|reflexivity|reflexivity] end; lia
    | progress (cbv beta iota zeta in E)
    | match goal with Ex : (_, _) = (?h, _) |- _ => is_var h; injection Ex as <- _ end
    | match goal with Ex : ?t0 = (?h, _) |- _ => is_var h;
        lazymatch t0 with context [match ?t with _ => _ end] => let Ey := fresh "Ey" in destruct t eqn:Ey; cbv beta iota zeta in Ex end end
    | match type of E with context [match ?t with _ => _ end] => let Ex := fresh "Ex" in destruct t eqn:Ex end ]).
Qed.

Section EP.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (bm : block) (om : Z).
Variables (slp : option (block * Z)) (csl : list cell).
Variable Rc : list massert.
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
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
Local Notation Pb o := (Vptr bb (Ptrofs.repr (so + o))).
Local Notation atl := (HdBase.atl kc bf).
Local Notation vslp := (vslp_of slp).

Definition TLE (sk p st : Z) : list (ident * val) :=
  [(_ptr, Pb p); (_start, Pb sk); (_skip, Vint (Int.repr sk)); (_state, Vint (Int.repr st));
   (_h1m__1, Vptr bm (Ptrofs.repr om)); (_slp, vslp); (_skip_update, Vint Int.zero)].

(** After the return: the value, [h1m] as written, [*slp] as copied, and
    every region that is not a local. *)
Definition EPOST (rv : int) (H1 SL : list cell) (R : list massert) (S : state) : Prop :=
  exists m', S = Returnstate (Vint rv) kc m' /\
  exists R', minv m0 fpw R' m' /\ In (mb Writable bm om (cmv H1)) R' /\
    (forall a, In a (slpR slp SL) -> In a R') /\
    (forall a, In a (R ++ Rc) -> (forall id ty L, In (id, ty) (fn_vars fmain) -> a <> mb Freeable (bf id) 0 L) -> In a R').

Ltac epi_ret :=
  repeat match goal with H : context [Int.repr (?p - ?sk + ?sk)] |- _ => replace (p - sk + sk) with p in H by lia end;
  lazymatch goal with Hm : minv _ _ ?R0 ?mm |- reaches (State _ _ _ _ _ ?mm) _ =>
    eapply r_return_g; [ev | csimpl; reflexivity | vnorm_eq | exact Hm | ];
    eapply frees_in; [exact Hm | exact Hnd | | ]
  end;
  [ let b := fresh "b" in let lo := fresh "lo" in let hi := fresh "hi" in let Hb := fresh "Hb" in
    let id := fresh "id" in let ty := fresh "ty" in let Hty := fresh "Hty" in let Ha := fresh "Ha" in let Hhi := fresh "Hhi" in
    intros b lo hi Hb; apply bl_in in Hb as (id & -> & -> & [ty Hty] & Ha & Hhi);
    split; [reflexivity|]; split; [exact (Hfr id ty Hty)|]; 
    let HA := fresh "HA" in
    match goal with |- exists L, In _ ?R0 /\ _ =>
      assert (HA : lin bf R0 id (Z.to_nat hi)) end;
    [ unfold ALLSZ in Ha; destruct Ha as [Ha | Ha];
      [ let Eh := fresh in injection Ha as <- Eh; eexists; split; [left; reflexivity | etransitivity; [eassumption | exact Eh]]
      | apply in_app_iff in Ha as [Ha | Ha];
        [ repeat apply lin_cons; apply lin_app_l; auto
        | repeat apply lin_cons; apply lin_app_r; auto ] ]
    | let L := fresh "L" in let HL1 := fresh "HL1" in let HL2 := fresh "HL2" in
      destruct HA as (L & HL1 & HL2); exists L; split; [exact HL1 | split; lia] ]
  | let R' := fresh "R'" in let m' := fresh "m'" in let HmR := fresh "HmR" in let Hk := fresh "Hk" in
    intros R' m' HmR Hk _; exists m'; split; [cbn [call_cont]; rewrite (call_cont_is _ Hkc); reflexivity|];
    exists R'; split; [exact HmR|]; 
    let Hnl := fresh "Hnl" in
    assert (Hnl : forall p0 b o L, Mem.valid_block m0 b -> (0 < length L)%nat ->
                   forall b' lo hi L', In (b', lo, hi) (blocks_of_env ge e) -> mb p0 b o L <> mb Freeable b' 0 L')
      by (let p0 := fresh in let b := fresh in let o := fresh in let L := fresh in let Hv := fresh in let Hl := fresh in
          let b' := fresh in let lo := fresh in let hi := fresh in let L' := fresh in let Hb := fresh in let E := fresh in
          let id := fresh in let ty := fresh in let Hty := fresh in
          intros p0 b o L Hv Hl b' lo hi L' Hb E; apply bl_in in Hb as (id & -> & _ & [ty Hty] & _);
          apply mb_blk in E; [|exact Hl]; apply (Hfr id ty Hty); rewrite <- E; exact Hv);
    split; [|split];
    [ apply Hk; [unfold h1x; repeat (first [left; reflexivity | right]) | apply Hnl; [exact Hbm | rewrite cmv_length; cbn; lia]]
    | let a := fresh "a" in intros a Ha; cbn [In] in Ha;
      first [ destruct Ha as [<- | []]; apply Hk; [repeat (first [left; reflexivity | right]) | apply Hnl; [assumption | match goal with H : length (cmv ?c) = _ |- (0 < length (cmv ?c))%nat => rewrite H; lia end]]
            | lazymatch type of Ha with False => destruct Ha end ]
    | let a := fresh "a" in let Ha := fresh "Ha" in let Hna := fresh "Hna" in
      intros a Ha Hna; apply Hk; [repeat right; exact Ha |];
      let b := fresh "b" in let lo := fresh "lo" in let hi := fresh "hi" in let L := fresh "L" in let Hb := fresh "Hb" in
      let id := fresh "id" in let ty := fresh "ty" in let Hty := fresh "Hty" in
      intros b lo hi L Hb; apply bl_in in Hb as (id & -> & _ & [ty Hty] & _); exact (Hna id ty L Hty) ] ].

Ltac epi_some :=
  destruct Hslp as (?Os1 & ?Os2 & ?Os3 & ?Os4 & ?Lsl);
  lazymatch goal with Hm : minv _ _ _ _ |- _ => cbn [app] in Hm end;
  lazymatch goal with Hm : minv _ _ (?A :: ?B :: ?R ++ ?C :: ?Rc) ?mm |- _ =>
    let Hm2 := fresh "Hm2" in
    assert (Hm2 : minv m0 fpw (A :: B :: C :: R ++ Rc) mm)
      by (eapply minv_perm; [|exact Hm]; apply perm_skip, perm_skip, Permutation_sym, Permutation_middle);
    clear Hm end;
  unfold h1x in *;
  repeat step;
  eapply r_if_g; [ev | unfold bool_val; cbn; cbv [Archi.ptr64 negb];
    match goal with |- context [Mem.weak_valid_pointer ?mm ?b ?z] =>
      let W := fresh in assert (W : Mem.weak_valid_pointer mm b z = true) by solve_wvalid; rewrite W end; reflexivity
    | reflexivity |];
  repeat step;
  lazymatch goal with Hm : minv _ _ _ ?mm |- reaches (State _ _ _ _ _ ?mm) _ =>
  eapply r_copy_g;
    [ evl | ev | reflexivity | reflexivity | exact Hm | find_index | solve_perm
    | lazymatch goal with |- m_pred (mb _ ?b _ _) _ => let F := fresh "HF" in mb_fact mm b F; exact F end
    | solve_ofs | first [reflexivity | apply csplit_whole; etransitivity; [eassumption|reflexivity] ]
    | solve_ofs
    | match goal with L1 : length (cmv csl) = _, L2 : length (cmv ?S) = 56%nat |- _ =>
        apply csplit_whole; rewrite L1, L2; reflexivity end
    | simpl_ge; first [lia | zrng] | solve_align | solve_align
    | left; let E := fresh in intros E; apply (Hfr _sl (Tunion _h1_sl noattr)); [cbn; tauto | rewrite E; assumption]
    | solve_wr | new_mem ] end;
  repeat step;
  rewrite app_nil_r in *; epi_ret.

Ltac epi_none :=
  repeat step; cbn [app] in *; unfold h1x in *; rewrite Int64.eq_true; cbn [negb]; repeat step; epi_ret.

Ltac epi_all :=
  lazymatch goal with HL : temps _ (TLE _ _ _) |- _ => unfold TLE in HL end;
  unfold EPOST;
  let Es := fresh "Es" in
  destruct slp as [[?bs ?os]|] eqn:Es; cbn [slpR vslp_of] in *;
  [ epi_some | epi_none ].

Lemma epi_ood S le m sk p st a0 a1 a2 a3 a4 a5 a6 a7 SLC R :
  atl _http_msg_ood S le m -> temps le (TLE sk p st) ->
  minv m0 fpw (mb Freeable (bf _sl) 0 (cmv SLC) :: mb Writable bm om (cmv (h1x a0 a1 a2 a3 a4 a5 a6 a7)) ::
               R ++ slpR slp csl ++ Rc) m ->
  locs bf R -> length (cmv SLC) = 56%nat ->
  0 <= sk <= Int.max_signed -> 0 <= p <= Int.max_signed -> so + p < Ptrofs.modulus -> so + sk < Ptrofs.modulus -> 0 <= so ->
  reaches S (EPOST Int.zero (h1x (Int.repr st) a1 a2 a3 (Int.repr p) a5 a6 a7) SLC R).
Proof.
  intros Hat HL Hm Hloc HSL Hp Hpm Hpo Hsko Hso.
  pose proof Hom as (Ho1 & Ho2 & Ho3).
  eapply reaches_atl; [exact Hat|]; clear Hat; at_label.
  epi_all.
Qed.

Lemma epi_invalid S le m sk p st a0 a1 a2 a3 a4 a5 a6 a7 SLC R :
  atl _http_msg_invalid S le m -> temps le (TLE sk p st) ->
  minv m0 fpw (mb Freeable (bf _sl) 0 (cmv SLC) :: mb Writable bm om (cmv (h1x a0 a1 a2 a3 a4 a5 a6 a7)) ::
               R ++ slpR slp csl ++ Rc) m ->
  locs bf R -> length (cmv SLC) = 56%nat ->
  0 <= sk <= Int.max_signed -> 0 <= p <= Int.max_signed -> so + p < Ptrofs.modulus -> so + sk < Ptrofs.modulus -> 0 <= so ->
  reaches S (EPOST Int.mone (h1x (Int.repr st) a1 a2 a3 (Int.repr p) a5 (Int.repr p) (Int.repr st)) SLC R).
Proof.
  intros Hat HL Hm Hloc HSL Hp Hpm Hpo Hsko Hso.
  pose proof Hom as (Ho1 & Ho2 & Ho3).
  eapply reaches_atl; [exact Hat|]; clear Hat; at_label.
  epi_all.
Qed.

Lemma epi_full S le m sk p st a0 a1 a2 a3 a4 a5 a6 a7 SLC R :
  atl _http_output_full S le m -> temps le (TLE sk p st) ->
  minv m0 fpw (mb Freeable (bf _sl) 0 (cmv SLC) :: mb Writable bm om (cmv (h1x a0 a1 a2 a3 a4 a5 a6 a7)) ::
               R ++ slpR slp csl ++ Rc) m ->
  locs bf R -> length (cmv SLC) = 56%nat ->
  0 <= sk <= Int.max_signed -> 0 <= p <= Int.max_signed -> so + p < Ptrofs.modulus -> so + sk < Ptrofs.modulus -> 0 <= so ->
  reaches S (EPOST (Int.repr (-2)) (h1x (Int.repr st) a1 a2 a3 (Int.repr p) a5 (Int.repr p) (Int.repr st)) SLC R).
Proof.
  intros Hat HL Hm Hloc HSL Hp Hpm Hpo Hsko Hso.
  pose proof Hom as (Ho1 & Ho2 & Ho3).
  eapply reaches_atl; [exact Hat|]; clear Hat; at_label.
  epi_all.
Qed.


(** After the [switch]: [http_msg_last_lf] breaks out of it. *)
Lemma epi_done le m sk p st a0 a1 a2 a3 a4 a5 a6 a7 SLC R :
  temps le (TLE sk p st) ->
  minv m0 fpw (mb Freeable (bf _sl) 0 (cmv SLC) :: mb Writable bm om (cmv (h1x a0 a1 a2 a3 a4 a5 a6 a7)) ::
               R ++ slpR slp csl ++ Rc) m ->
  locs bf R -> length (cmv SLC) = 56%nat ->
  0 <= sk <= Int.max_signed -> 0 <= p <= Int.max_signed -> so + p < Ptrofs.modulus -> so + sk < Ptrofs.modulus -> 0 <= so ->
  reaches (State fmain Sbreak (lf_k kc) e le m) (EPOST (Int.repr p) (h1x (Int.repr st) a1 a2 a3 (Int.repr p) a5 a6 a7) SLC R).
Proof.
  intros HL Hm Hloc HSL Hp Hpm Hpo Hsko Hso.
  pose proof Hom as (Ho1 & Ho2 & Ho3).
  let r := find_label_syn _http_msg_last_lf kc in
  let E2 := fresh in
  assert (E2 : find_label _http_msg_last_lf (fn_body fmain) kc = r) by (vm_compute; reflexivity);
  unfold lf_k; rewrite E2; clear E2.
  epi_all.
Qed.
End EP.
