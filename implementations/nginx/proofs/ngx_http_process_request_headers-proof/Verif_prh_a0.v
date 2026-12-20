(** * ngx_http_process_request_headers: [n = ngx_http_read_request_header(r)]
    and [if (n == NGX_AGAIN || n == NGX_ERROR) break;] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv
  PrhMem PrhLemmas PrhStale PrhHinv.
Local Open Scope logic.

Ltac tcs := solve [entailer!; first [apply isptr_is_pointer_or_null; auto | auto]].
Ltac fw := forward; try tcs.
Ltac rsimpl := cbn [s_buf s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els s_h s_ob set_h set_ob set_buf set_par set_rl
  set_cnt set_ling set_hst set_lv set_cf set_els] in *.
Ltac unf := unfold req_mem, req_fields, pfx_fields, buf_rep.

Definition a_read : statement :=
  Eval cbv in match partA with Sifthenelse _ (Ssequence _ x) _ => x | _ => Sskip end.

Section A0.
Context {Espec : OracleKind}.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname).
Local Notation Delta0 := (func_tycontext f_ngx_http_process_request_headers Vprog (Gprog P) nil).
Hypothesis Gok : g_ok G.

(** After the allocation, if any. *)
Definition AFT (its : list itr) (S : rs) : environ -> mpred := (
  EX S1 : rs, EX e : list ev, EX k1 : Z,
  PROP ((~ full S /\ e = [] /\ S1 = S) \/
        (full S /\ alloc_ok S S1 /\ e = [EvAlloc NGX_OK (b_ptr (s_buf S1))]);
        sinv S1; s_cf S1 = s_cf S; stale_ok G S1; hinv S1)
  LOCAL (temp _rc (vl NGX_AGAIN); temp _r (g_r G); temp _c (g_c G); temp _cmcf (g_cmcf G);
         gvars (g_gv G))
  SEP (ev_rep G (vi 0); frame_rep P G; conn_rep P G;
       req_mem P G S1 k1; srv_rep G (s_cf S); ghost_var gsh1 (l ++ evs_of its ++ e) g; RW P g))%assert.

(** [header_name_start] when the buffer is full. *)
Lemma full_hns S :
  sinv S -> full S ->
  p_hns (s_pf S) = nullval \/
  exists a, 0 <= a <= b_pos (s_buf S) /\ p_hns (s_pf S) = offset_val a (b_base (s_buf S)) /\
    (st (s_m S) <> SStart -> a = line_start (s_m S)).
Proof.
  intros (Pb & Pbp & Hpos & Hlast & Hcap & Htl & Hg & Hni & Hidx & Hlc & Hpf & Hok & _) Hf.
  unfold full in Hf. destruct (st (s_m S)) eqn:Est.
  1: { destruct (Hok eq_refl) as [N | [(a & Ha & E) | Z]]; [left; auto | right | lia].
       exists a. split; auto. split; auto. congruence. }
  all: right; destruct Hpf as (Hpn & _); unfold good in Hg; rewrite Est in Hg;
    destruct Hg as (_ & Hg); try congruence.
  all: repeat match goal with H : exists _, _ |- _ => destruct H end;
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: exists x; split; [lia|]; split;
    [rewrite H in Hpn; exact Hpn | intros _; unfold line_start; rewrite H; reflexivity].
Qed.

Lemma a_read_ok its S R :
  chain G S0 true its (RNext true S) -> sinv S -> cf_ok G (s_cf S) ->
  semax Delta0 (AFT its S) a_read
    (overridePost (MIDA P G S0 l g 0)
       (loop1_ret_assert (INV P G S0 l g 0) (overridePost (BRK P G S0 l g 0) R))).
Proof.
  intros Hch Hs Hcf.
  destruct Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  destruct R as [Rn Rb Rc Rr]. unfold overridePost, loop1_ret_assert.
  unfold AFT, a_read. abbreviate_semax.
  Intros S1 e k1. rename H into He1, H0 into Hs1, H1 into Ecf, H2 into Hst1, H3 into Hh1.
  rewrite <- Ecf.
  pose proof Hs1 as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
  assert (Hcf1 : cf_ok G (s_cf S1)) by (rewrite Ecf; exact Hcf).
  forward_call (G, S1, k1, l ++ evs_of its ++ e, g).
  Intros vret. destruct vret as [[[n nb] S2] k2]. simpl fst in *; simpl snd in *.
  viewshift_SEP 0 (ghost_var gsh1 ((l ++ evs_of its ++ e) ++ [EvRead n nb]) g * RW P g).
  { go_lowerx. rewrite sepcon_emp. apply bupd_fupd. }
  rename H into Hrd, H0 into Erh, H1 into Ero.
  assert (Ecf2 : s_cf S2 = s_cf S1) by apply Hrd.
  assert (Hnr : -2 <= n <= Int64.max_signed).
  { pose proof Hrd as Hrd'. unfold read_ok in Hrd'.
    destruct Hrd' as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&Hif).
    destruct (_ <? _) eqn:Elt in Hif;
      [destruct Hif as (-> & _) | destruct Hif as [(->&_)|[->|(?&_)]]];
      unfold NGX_AGAIN, NGX_ERROR, b_last in *; try rep_lia.
    all: try (apply Z.ltb_lt in Elt; rep_lia). }
  destruct (Z.eqb_spec n NGX_ERROR) as [En | En].
  { (* NGX_ERROR: the request is gone *)
    subst n. Intros cv.
    match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
      forward_if (PROPx P (LOCALx (temp _t'3 (Vint Int.one) :: Q) (SEPx R))) end.
    { forward. entailer!. }
    { forward. entailer!. }
    forward_if; [| exfalso; apply Int.one_not_zero; assumption].
    forward.
    destruct (chain_a_end G S0 its S (e ++ [EvRead NGX_ERROR nb]) RGone) as [Hc He]; auto.
    { replace (inl RGone) with (if NGX_ERROR =? NGX_AGAIN then inl (RAlive S2)
                                else if NGX_ERROR =? NGX_ERROR then inl RGone else inr S2)
        by reflexivity.
      eapply PA_read; eauto. }
    { discriminate. }
    unfold BRK, FRAME, fin_rep, gone_rep. Exists (its ++ [IT S true (e ++ [EvRead NGX_ERROR nb]) None [] None RGone]) RGone.
    rewrite He. rewrite <- !app_assoc. simpl app.
    Exists cv (s_cf S1). entailer!. }
  destruct (Z.eqb_spec n NGX_AGAIN) as [Ea | Ea].
  { (* NGX_AGAIN: wait for more bytes *)
    subst n. Intros.
    match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
      forward_if (PROPx P (LOCALx (temp _t'3 (Vint Int.one) :: Q) (SEPx R))) end.
    { forward. entailer!. }
    { exfalso. match goal with H : Int64.repr _ <> _ |- _ => apply H; reflexivity end. }
    forward_if; [| exfalso; apply Int.one_not_zero; assumption].
    forward.
    destruct (chain_a_end G S0 its S (e ++ [EvRead NGX_AGAIN nb]) (RAlive S2)) as [Hc He]; auto.
    { replace (inl (RAlive S2)) with (if NGX_AGAIN =? NGX_AGAIN then inl (RAlive S2)
                                else if NGX_AGAIN =? NGX_ERROR then inl RGone else inr S2)
        by reflexivity.
      eapply PA_read; eauto. }
    { discriminate. }
    (* the request waits: the next call's precondition *)
    pose proof (sinv_read_again S1 nb S2 Hs1 Hrd) as Hs2.
    pose proof (stale_read G S1 NGX_AGAIN nb S2 Hrd Hst1) as Hst2.
    pose proof (hinv_read S1 NGX_AGAIN nb S2 Hrd ltac:(discriminate) Erh Ero Hh1) as Hh2.
    assert (Hcf2 : cf_ok G (s_cf S2)) by (rewrite Ecf2, Ecf; exact Hcf).
    unfold BRK, FRAME, fin_rep. Exists (its ++ [IT S true (e ++ [EvRead NGX_AGAIN nb]) None [] None (RAlive S2)]) (RAlive S2).
    rewrite prop_true_andp by (split; [exact Hs2 | split; [exact Hcf2 | exact Hst2]]).
    rewrite (prop_true_andp (hinv S2)) by exact Hh2.
    rewrite He. rewrite <- !app_assoc. rewrite Ecf2. simpl app.
    Exists k2. entailer!. }
  (* bytes: on to the parser *)
  Intros.
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx (temp _t'3 (Vint Int.zero) :: Q) (SEPx R))) end.
  { exfalso. apply Ea. match goal with H : Int64.eq _ _ = true |- _ =>
      apply Int64.same_if_eq in H;
      change (Int.signed (Int.neg (Int.repr 2))) with (-2) in H;
      apply repr_inj_signed64 in H; [exact H | rep_lia | rep_lia] end. }
  { forward. entailer!.
    assert (E : Int64.eq (Int64.repr n) (Int64.repr (-1)) = false).
    { destruct (Int64.eq _ _) eqn:E; auto. apply Int64.same_if_eq in E.
      apply repr_inj_signed64 in E; [contradiction | rep_lia | rep_lia]. }
    unfold Int64.cmp.
    match goal with |- context [Int64.eq (Int64.repr n) ?x] =>
      replace x with (Int64.repr (-1)) by reflexivity end.
    rewrite E. reflexivity. }
  forward_if; [contradiction|].
  forward.
  destruct (sinv_read S1 n nb S2 Hs1 Hrd Ea En) as [Hs2 Hl2].
  pose proof (stale_read G S1 n nb S2 Hrd Hst1) as Hst2.
  pose proof (hinv_read S1 n nb S2 Hrd En Erh Ero Hh1) as Hh2.
  unfold MIDA. Exists its S true (e ++ [EvRead n nb]) S2 k2.
  rewrite Ecf2, Ecf. rewrite <- !app_assoc. unfold loc, FRAME. simpl app.
  entailer!.
  replace (inr S2) with (if n =? NGX_AGAIN then inl (RAlive S2)
                         else if n =? NGX_ERROR then inl RGone else inr (A := result) S2)
    by (rewrite (proj2 (Z.eqb_neq _ _) Ea), (proj2 (Z.eqb_neq _ _) En); reflexivity).
  eapply PA_read; eauto.
Qed.

End A0.
