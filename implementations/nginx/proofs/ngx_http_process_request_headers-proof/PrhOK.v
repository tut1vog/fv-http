(** * ngx_http_process_request_headers: the NGX_OK block, its parts

    [okblock] (PrhB.v) is proved in four lemmas, each from a point of the
    block to its end: [Verif_prh_ok.v] (request_length, the skip),
    [Verif_prh_ok2.v] (count, push), [Verif_prh_ok3.v] (the element, the
    NUL stores, pnalloc), [Verif_prh_ok4.v] (the lowcase key),
    [Verif_prh_ok5.v] (hash_find, the handler).  Here: the statements
    from each point, the assertions there and the pure lemmas. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv
  PrhMem PrhMemB PrhLemmas PrhB.
From NginxFV Require PrhLemmas_sinv.
Import VST.floyd.proofauto.
Local Open Scope logic.

Definition sq2 (s : statement) := match s with Ssequence _ b => b | _ => Sskip end.

(** From the count test, the element's hash, the lowcase test, hash_find. *)
Definition okR2 : statement := Eval cbv beta iota delta [okblock sq2] in sq2 (sq2 okblock).
Definition okR5 : statement := Eval cbv beta iota delta [okR2 sq2] in sq2 (sq2 (sq2 okR2)).
Definition okR12 : statement :=
  Eval cbv beta iota delta [okR5 sq2] in sq2 (sq2 (sq2 (sq2 (sq2 (sq2 (sq2 okR5)))))).
Definition okR14 : statement :=
  Eval cbv beta iota delta [okR5 sq2] in sq2 (sq2 (sq2 (sq2 (sq2 (sq2 (sq2 (sq2 (sq2 okR5)))))))).
Definition okR15 : statement := Eval cbv beta iota delta [okR14 sq2] in sq2 okR14.

Section OK.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname).

Definition LOCOK (S2 : rs) : list localdef :=
  [temp _rc (vl NGX_OK); temp _r (g_r G); temp _c (g_c G); temp _cmcf (g_cmcf G);
   gvars (g_gv G); temp _cscf (c_cscf (s_cf S2))].

Definition okpost N R : ret_assert :=
  overridePost N (loop1_ret_assert (INV P G S0 l g 0) (overridePost (BRK P G S0 l g 0) R)).

(** Not skipped; request_length counted. *)
Definition OK1 (its : list itr) (S2 : rs) (k1 : Z) (m1 : pm) (e1 : list ev) (k : Z) :
  environ -> mpred :=
  PROPx [skip S2 m1 = false]
  (LOCALx (LOCOK S2)
  (SEPx [data_at (g_sh G) tev (g_c G, vi 0) (g_rev G); frame_rep P G; conn_rep G;
        req_mem P G (done_state S2 k1 m1) k; srv_rep G (s_cf S2);
        ghost_var gsh1 (l ++ evs_of its ++ e1) g; RW P g])).

(** The count incremented, the element [p] pushed. *)
Definition S_push (S2 : rs) (k1 : Z) (m1 : pm) (lv : reptype tlist) : rs :=
  set_lv lv (set_cnt (s_cnt (done_state S2 k1 m1) + 1) (done_state S2 k1 m1)).

Definition OK2 (its : list itr) (S2 : rs) (k1 : Z) (m1 : pm) (e1 : list ev) : environ -> mpred :=
  @exp (environ -> mpred) _ val (fun p => @exp (environ -> mpred) _ (reptype tlist) (fun lv =>
  @exp (environ -> mpred) _ Z (fun k =>
  PROPx [skip S2 m1 = false; s_cnt S2 < c_mx (s_cf S2); p <> nullval]
  (LOCALx (temp _h p :: LOCOK S2)
  (SEPx [data_at (g_sh G) tev (g_c G, vi 0) (g_rev G); frame_rep P G; conn_rep G;
        req_mem P G (S_push S2 k1 m1 lv) k; data_at_ Tsh telt p; srv_rep G (s_cf S2);
        ghost_var gsh1 ((l ++ evs_of its ++ e1) ++ [EvPush p]) g; RW P g]))))).

(** The NUL bytes stored, the element filled but its lowcase key. *)
Definition S_nul (S2 : rs) (k1 : Z) (m1 : pm) (lv : reptype tlist) : rs :=
  let D := done_state S2 k1 m1 in
  set_lv lv (set_cnt (s_cnt D + 1)
    (set_buf (BF (b_ptr (s_buf D)) (b_base (s_buf D)) (b_cap (s_buf D)) (nul_bufs D m1)
                 (b_tl (s_buf D)) (b_pos (s_buf D))) D)).

(** The NUL bytes stored, the element's hash, key and value. *)
Definition OK25 (its : list itr) (S2 : rs) (k1 : Z) (m1 : pm) (e1 : list ev) : environ -> mpred :=
  @exp (environ -> mpred) _ val (fun p => @exp (environ -> mpred) _ (reptype tlist) (fun lv =>
  @exp (environ -> mpred) _ Z (fun k =>
  PROPx [skip S2 m1 = false; s_cnt S2 < c_mx (s_cf S2); p <> nullval]
  (LOCALx (temp _h p :: LOCOK S2)
  (SEPx [data_at (g_sh G) tev (g_c G, vi 0) (g_rev G); frame_rep P G; conn_rep G;
        req_mem P G (S_nul S2 k1 m1 lv) k;
        data_at Tsh telt (el_val (elt_of S2 m1 p Vundef Vundef)) p;
        srv_rep G (s_cf S2);
        ghost_var gsh1 ((l ++ evs_of its ++ e1) ++ [EvPush p]) g; RW P g]))))).

Definition OK3 (its : list itr) (S2 : rs) (k1 : Z) (m1 : pm) (e1 : list ev) : environ -> mpred :=
  @exp (environ -> mpred) _ val (fun p => @exp (environ -> mpred) _ (reptype tlist) (fun lv =>
  @exp (environ -> mpred) _ Z (fun k => @exp (environ -> mpred) _ val (fun q =>
  PROPx [skip S2 m1 = false; s_cnt S2 < c_mx (s_cf S2); p <> nullval; q <> nullval]
  (LOCALx (temp _h p :: LOCOK S2)
  (SEPx [data_at (g_sh G) tev (g_c G, vi 0) (g_rev G); frame_rep P G; conn_rep G;
        req_mem P G (S_nul S2 k1 m1 lv) k;
        data_at Tsh telt (el_val (elt_of S2 m1 p q Vundef)) p;
        data_at_ Tsh (tarray tuchar (e_klen (elt_of S2 m1 p q Vundef))) q;
        srv_rep G (s_cf S2);
        ghost_var gsh1 (((l ++ evs_of its ++ e1) ++ [EvPush p]) ++ [EvPnalloc q]) g; RW P g])))))).

(** The element stored. *)
Definition OK4 (its : list itr) (S2 : rs) (k1 : Z) (m1 : pm) (e1 : list ev) : environ -> mpred :=
  @exp (environ -> mpred) _ val (fun p => @exp (environ -> mpred) _ (reptype tlist) (fun lv =>
  @exp (environ -> mpred) _ Z (fun k => @exp (environ -> mpred) _ val (fun q =>
  PROPx [skip S2 m1 = false; s_cnt S2 < c_mx (s_cf S2); p <> nullval; q <> nullval]
  (LOCALx (temp _h p :: LOCOK S2)
  (SEPx [data_at (g_sh G) tev (g_c G, vi 0) (g_rev G); frame_rep P G; conn_rep G;
        req_mem P G (stored_state (done_state S2 k1 m1) m1 lv (elt_of S2 m1 p q Vundef)) k;
        srv_rep G (s_cf S2);
        ghost_var gsh1 (((l ++ evs_of its ++ e1) ++ [EvPush p]) ++ [EvPnalloc q]) g; RW P g])))))).

End OK.

(** ** Pure lemmas *)

Lemma find_val_cases G key s :
  g_ok G ->
  find_val G key s = nullval \/
  (isptr (find_val G key s) /\ exists off f, hh_info (g_hh G) (find_val G key s) = Some (off, f)).
Proof.
  intros (Rsh & Tne & WF & Tent & _).
  unfold find_val. destruct (hash_find val (g_tbl G) key (bytes s)) as [v|] eqn:E; [right | left; auto].
  unfold hash_find in E.
  destruct (nth_error (g_tbl G) _) as [[es|]|] eqn:Hn; try discriminate.
  apply find_bucket_In in E. pose proof (entries_In _ _ _ _ _ Hn E) as Hi.
  destruct (Tent _ _ Hi) as (_ & off & f & Hh & Hp). eauto.
Qed.

Lemma hh_info_in (L : list (val * (val * val) * Z * val)) v off f :
  hh_info L v = Some (off, f) -> exists nm, In (v, nm, off, f) L.
Proof.
  induction L as [|[[[p nm] o] h] L IH]; simpl; [discriminate|].
  match goal with |- context [if ?c then _ else _] => destruct c as [->|] end.
  - intro H. inversion H; subst. eauto.
  - intro H. destruct (IH H) as [nm' ?]. eauto.
Qed.

Lemma iter_sepcon_in {A} (f : A -> mpred) L x :
  In x L -> exists L1 L2, iter_sepcon f L = f x * iter_sepcon f (L1 ++ L2) /\
                          L = L1 ++ x :: L2.
Proof.
  intro H. destruct (in_split x L H) as (L1 & L2 & ->). exists L1, L2. split; auto.
  rewrite !iter_sepcon_app. simpl. apply pred_ext; cancel.
Qed.

Lemma iter_sepcon_in' {A} (f : A -> mpred) L1 L2 x :
  f x * iter_sepcon f (L1 ++ L2) = iter_sepcon f (L1 ++ x :: L2).
Proof. rewrite !iter_sepcon_app. simpl. apply pred_ext; cancel. Qed.

Lemma lowb_vals s : map Vubyte (lowb s) = map vlow (bytes s).
Proof.
  unfold lowb, bytes, vlow, Vubyte. rewrite !map_map. apply map_ext. intro c.
  rewrite Byte.unsigned_repr; auto.
  pose proof (tolower_range (Byte.unsigned c) ltac:(rep_lia)). rep_lia.
Qed.

Lemma Zlength_lowb s : Zlength (lowb s) = Zlength s.
Proof. unfold lowb. rewrite Zlength_map. reflexivity. Qed.

Lemma vb_lower s : map PH.vb (lower s) = map vlow s.
Proof. unfold lower. rewrite map_map. reflexivity. Qed.

Lemma nul_upd (bs : list byte) (tl : list val) i :
  0 <= i < Zlength bs ->
  upd_Znth i (map Vubyte bs ++ tl) (Vint (Int.repr 0)) = map Vubyte (upd_Znth i bs Byte.zero) ++ tl.
Proof.
  intro. rewrite upd_Znth_app1 by (rewrite Zlength_map; lia).
  change (Vint (Int.repr 0)) with (Vubyte Byte.zero). rewrite upd_Znth_map. reflexivity.
Qed.

Lemma arr_eq3 sh n (v : list val) p x :
  0 <= x <= n -> Zlength v = n ->
  data_at sh (tarray tuchar n) v p =
  data_at sh (tarray tuchar x) (sublist 0 x v) p *
  data_at sh (tarray tuchar (n - x)) (sublist x n v) (offset_val x p).
Proof.
  intros Hx Hv.
  assert (E : v = sublist 0 x v ++ sublist x n v) by (rewrite sublist_rejoin by lia; rewrite sublist_same; auto).
  apply pred_ext.
  - rewrite E at 1. apply arr_split; auto; rewrite Zlength_sublist; lia.
  - rewrite E at 3. apply arr_merge; auto; rewrite Zlength_sublist; lia.
Qed.

Lemma sublist_nul (bs : list byte) a b x y z :
  0 <= a <= b -> b <= Zlength bs -> b <= x < Zlength bs -> b <= y < Zlength bs ->
  sublist a b (upd_Znth y (upd_Znth x bs z) z) = sublist a b bs.
Proof. intros. list_solve. Qed.

Lemma arr_upd_merge sh n (v : list val) p x i z :
  0 <= x <= i -> i < n -> Zlength v = n ->
  data_at sh (tarray tuchar x) (sublist 0 x v) p *
  data_at sh (tarray tuchar (n - x)) (upd_Znth (i - x) (sublist x n v) z) (offset_val x p) |--
  data_at sh (tarray tuchar n) (upd_Znth i v z) p.
Proof.
  intros. rewrite (arr_eq3 sh n (upd_Znth i v z) p x) by (rewrite ?Zlength_upd_Znth; lia).
  replace (sublist 0 x (upd_Znth i v z)) with (sublist 0 x v) by list_solve.
  replace (sublist x n (upd_Znth i v z)) with (upd_Znth (i - x) (sublist x n v) z) by list_solve.
  auto.
Qed.

Lemma Zlength_buf (B : bf) :
  Zlength (b_tl B) = b_cap B - Zlength (b_bs B) ->
  Zlength (map Vubyte (b_bs B) ++ b_tl B) = b_cap B.
Proof. intro. rewrite Zlength_app, Zlength_map. lia. Qed.

Lemma vl_mod x : Int64.repr (x mod 2 ^ 64) = Int64.repr x.
Proof.
  rewrite <- (Int64.repr_unsigned (Int64.repr x)), Int64.unsigned_repr_eq. reflexivity.
Qed.

Lemma arr_mid sh n (v : list val) p x y :
  0 <= x <= y -> y <= n -> Zlength v = n ->
  data_at sh (tarray tuchar n) v p =
  data_at sh (tarray tuchar x) (sublist 0 x v) p *
  data_at sh (tarray tuchar (y - x)) (sublist x y v) (offset_val x p) *
  data_at sh (tarray tuchar (n - y)) (sublist y n v) (offset_val y p).
Proof.
  intros. rewrite (arr_eq3 sh n v p x) by lia.
  rewrite (arr_eq3 sh (n - x) (sublist x n v) (offset_val x p) (y - x)) by (rewrite ?Zlength_sublist; lia).
  rewrite offset_offset_val. replace (x + (y - x)) with y by lia.
  replace (n - x - (y - x)) with (n - y) by lia.
  rewrite !sublist_sublist by lia. replace (0 + x) with x by lia. replace (y - x + x) with y by lia.
  replace (n - x + x) with n by lia. rewrite sepcon_assoc. auto.
Qed.

Lemma lowcase_vals au (bs : list byte) lcs k m a b :
  b <= Zlength bs -> final au (bytes bs) 0 k m -> hns m = Some a -> hne m = Some b ->
  b - a = idx m -> lc m = lcs ->
  sublist 0 (b - a) (map PH.vb lcs) = map Vubyte (lowb (sublist a b bs)).
Proof.
  intros Hb Hf Ha Hb' Hi <-.
  rewrite sublist_map. rewrite (final_lowcase_copy au (bytes bs) 0 k m a b); auto;
    [| lia | unfold bytes; rewrite Zlength_map; auto].
  rewrite vb_lower, lowb_vals. unfold bytes. rewrite sublist_map. reflexivity.
Qed.
