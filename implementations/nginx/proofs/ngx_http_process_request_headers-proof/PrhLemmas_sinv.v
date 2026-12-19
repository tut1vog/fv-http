(** * The state invariant [sinv] across the loop's steps (for [PrhLemmas.v]) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhLemmas_run.
Local Open Scope Z_scope.

Ltac dsinv H :=
  unfold sinv in H;
  destruct H as (Pb & Pp & Hpos & Hlast & Hcap & Htl & G & Nign & Hidx & Hlc & PR & HNS & Hcnt & Hels & RL).

Lemma Zlength_bytes' s : Zlength (bytes s) = Zlength s.
Proof. unfold bytes. apply Zlength_map. Qed.

(** What the parser's run from the state of [sinv] gives. *)
Lemma run_out S :
  sinv S ->
  let au := negb (c_au (s_cf S) =? 0) in let s := bytes (b_bs (s_buf S)) in
  let o := parse_of S in
  Props_header.result au s 0 o /\ Zlength (lc (out_m o)) = 32 /\ 0 <= idx (out_m o) < 32 /\
  Forall byterange (lc (out_m o)) /\
  (forall m1, o = OAgain m1 -> st m1 <> SIgnore /\
     (st m1 = SStart -> b_pos (s_buf S) = b_last (s_buf S) /\ m1 = s_m S)).
Proof.
  intros SI au s o. pose proof SI as SI'. dsinv SI'.
  assert (Hl : Zlength (lc (s_m S)) = 32) by (destruct G; auto).
  unfold o, parse_of, prun, parse. fold au. fold s.
  unfold b_last in *.
  split; [|split; [|split; [|split]]].
  - apply run_good; auto; unfold s; rewrite ?Zlength_bytes'; lia.
  - apply run_bound; auto.
  - apply run_bound; auto.
  - apply run_lcr; auto. apply Forall_skipn'. apply bytes_br.
  - intros m1 E. destruct (run_noign au s _ _ _ m1 Nign E) as [A B]. split; auto.
    intro Es. destruct (B Es) as [Hn ->]. split; auto.
    assert (length (skipn (Z.to_nat (b_pos (s_buf S))) s) = 0)%nat by (rewrite Hn; reflexivity).
    rewrite length_skipn in H. unfold s in H. rewrite <- (Zlength_bytes' (b_bs (s_buf S))) in *.
    rewrite Zlength_correct in *. lia.
Qed.


Lemma bytes_sublist a b s : bytes (sublist a b s) = sublist a b (bytes s).
Proof. unfold bytes. rewrite sublist_map. reflexivity. Qed.

Lemma line_start_bound S :
  sinv S -> st (s_m S) <> SStart ->
  hns (s_m S) = Some (line_start (s_m S)) /\ 0 <= line_start (s_m S) < b_pos (s_buf S).
Proof.
  intros SI N. dsinv SI. destruct G as [_ G]. unfold line_start, optz.
  destruct (st (s_m S)); try congruence;
  decompose [ex and] G; match goal with E : hns _ = Some _ |- _ => rewrite E end; split; auto; lia.
Qed.

(** [request_length]: the parser's result starts no line before [cs]. *)
Lemma good_cs S :
  sinv S -> good (negb (c_au (s_cf S) =? 0)) (bytes (b_bs (s_buf S))) (cs S) (b_pos (s_buf S)) (s_m S).
Proof.
  intros SI. dsinv SI. destruct G as [Hl G]. split; [exact Hl|].
  unfold cs, line_start, optz. destruct (st (s_m S)); auto;
  decompose [ex and] G; match goal with E : hns _ = Some _ |- _ => rewrite E end; cbv iota;
  repeat match goal with |- exists _, _ => eexists end; repeat (first [eassumption | reflexivity | lia | split]).
Qed.

Lemma cs_range S : sinv S -> 0 <= cs S <= b_pos (s_buf S).
Proof.
  intros SI. pose proof SI as SI'. dsinv SI'. destruct RL as (_ & Hc & _).
  unfold cs in *. destruct (st (s_m S)) eqn:Est; try lia;
  destruct (line_start_bound S SI ltac:(congruence)); lia.
Qed.

Lemma run_cs S :
  sinv S -> Props_header.result (negb (c_au (s_cf S) =? 0)) (bytes (b_bs (s_buf S))) (cs S) (parse_of S).
Proof.
  intros SI. pose proof (cs_range S SI) as Hc. pose proof (good_cs S SI) as GC.
  pose proof SI as SI'. dsinv SI'.
  unfold parse_of, prun, parse. unfold b_last in *.
  apply run_good; auto; rewrite ?Zlength_bytes'; lia.
Qed.

Lemma good_hns au s lo k m :
  good au s lo k m -> st m <> SStart -> st m <> SIgnore -> lo <= line_start m < k.
Proof.
  intros [_ G] N1 N2. unfold line_start, optz. destruct (st m); try congruence;
  decompose [ex and] G; match goal with E : hns _ = Some _ |- _ => rewrite E end; lia.
Qed.

Lemma shift_trim_hns a m :
  st m <> SStart -> st m <> SIgnore -> hns m = Some a -> hns (shift a (trim m)) = Some 0.
Proof.
  destruct m as [q h i l v a1 a2 a3 a4]; destruct q; simpl; intros; try congruence; subst;
  simpl; f_equal; lia.
Qed.

Lemma shift_trim_fields a m :
  st (shift a (trim m)) = st m /\ idx (shift a (trim m)) = idx m /\
  lc (shift a (trim m)) = lc m /\ hsh (shift a (trim m)) = hsh m /\
  inv (shift a (trim m)) = inv m.
Proof. destruct m as [q h i l v a1 a2 a3 a4]; destruct q; repeat split. Qed.

Lemma sinv_alloc_nonstart S S' :
  sinv S -> alloc_ok S S' -> st (s_m S) <> SStart -> sinv S'.
Proof.
  intros SI A N. destruct (line_start_bound S SI N) as [Ea Ha].
  pose proof SI as SI'. dsinv SI'.
  unfold alloc_ok in A.
  destruct A as (Q1 & Q2 & Q3 & Q4 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & Erc & A).
  assert (A' : let a := line_start (s_m S) in
       b_bs (s_buf S') = sublist a (b_pos (s_buf S)) (b_bs (s_buf S)) /\
       b_pos (s_buf S') = b_pos (s_buf S) - a /\
       s_m S' = shift a (trim (s_m S)) /\ p_inv (s_pf S') = p_inv (s_pf S) /\
       pf_rel (b_base (s_buf S')) (s_m S') (s_pf S'))
    by (destruct (st (s_m S)); first [congruence | exact A]).
  clear A. simpl in A'. destruct A' as (Ebs & Epos & Em & Einv & PR').
  set (a := line_start (s_m S)) in *.
  assert (Hcs' : cs S' = 0).
  { unfold cs, line_start. rewrite Em, (shift_trim_hns a (s_m S) N Nign Ea).
    rewrite (proj1 (shift_trim_fields a (s_m S))). destruct (st (s_m S)); try reflexivity; congruence. }
  assert (RL' : rlok S').
  { destruct RL as (R0 & _). unfold rlok. rewrite Hcs', E1, Epos. lia. }
  destruct (shift_trim_fields a (s_m S)) as (Hst & Hix & Hlc' & _). rewrite <- Em in Hst, Hix, Hlc'.
  unfold sinv. unfold b_last in *. rewrite Ebs, Epos, E6, E7.
  rewrite Ebs, Zlength_sublist in Q4 by lia. pose proof (Zlength_nonneg (b_tl (s_buf S'))).
  rewrite Zlength_sublist by lia.
  split; [auto|]. split; [auto|]. split; [lia|]. split; [lia|]. split; [auto|].
  split; [lia|].
  split.
  { rewrite bytes_sublist, Em.
    pose proof (good_shift (negb (c_au (s_cf S) =? 0)) (bytes (b_bs (s_buf S))) (b_pos (s_buf S))
                   (s_m S) G ltac:(rewrite Zlength_bytes'; lia) N Nign) as GS.
    simpl in GS. rewrite Ea in GS. exact GS. }
  rewrite Hst, Hix, Hlc'. split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|].
  split; [intro; contradiction|]. rewrite E2. split; [auto|]. split; [auto|exact RL'].
Qed.

(** [sinv_alloc] in [sw_start] holds if [alloc_ok] keeps only the fields the
    state needs ([s_m S' = trim m]): the pointers of [s_m S] are offsets
    into the old buffer, and [pf_rel] reads them against the new one. *)
Lemma sinv_alloc_start_trim S S' :
  sinv S -> st (s_m S) = SStart ->
  isptr (b_ptr (s_buf S')) -> isptr (b_base (s_buf S')) -> 0 < b_cap (s_buf S') <= Int64.max_signed ->
  Zlength (b_tl (s_buf S')) = b_cap (s_buf S') - b_last (s_buf S') ->
  s_cnt S' = s_cnt S -> s_cf S' = s_cf S -> s_els S' = s_els S ->
  b_bs (s_buf S') = [] -> b_pos (s_buf S') = 0 -> s_m S' = trim (s_m S) -> s_pf S' = s_pf S ->
  s_rl S' = s_rl S -> s_rl S + b_cap (s_buf S') <= Int64.max_signed ->
  sinv S'.
Proof.
  intros SI Est Q1 Q2 Q3 Q4 E2 E6 E7 Ebs Epos Em Epf E1 Erc. dsinv SI.
  assert (RL' : rlok S').
  { destruct RL as (R0 & _). unfold rlok, cs. rewrite Em, Epos, E1. unfold trim. rewrite Est. simpl. lia. }
  destruct G as [Hl _].
  unfold sinv, b_last in *. rewrite Ebs, Epos, E6, E7, E2, Em, Epf in *.
  rewrite Zlength_nil in *.
  unfold trim; rewrite Est; simpl.
  split; [auto|]. split; [auto|]. split; [lia|]. split; [lia|]. split; [auto|].
  split; [lia|]. split; [split; [exact Hl|exact I]|].
  split; [discriminate|]. split; [auto|]. split; [auto|].
  split; [destruct PR as (_ & _ & _ & _ & P5); unfold pf_rel; simpl; auto|].
  split; [intros _; right; right; reflexivity|]. split; [auto|]. split; [auto|exact RL'].
Qed.

Lemma sinv_read_pf S n nb S' :
  sinv S -> read_ok S n nb S' -> n <> NGX_AGAIN -> n <> NGX_ERROR ->
  sinv S' /\ 0 < b_last (s_buf S').
Proof.
  intros SI R N1 N2. unfold read_ok in R.
  destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & R).
  destruct (b_pos (s_buf S) <? b_last (s_buf S)) eqn:Elt.
  - destruct R as (_ & _ & ->). apply Z.ltb_lt in Elt. split; auto.
    dsinv SI. lia.
  - destruct R as [(? & _) | [? | (Hn & Hnb & Ebs)]]; try contradiction.
    apply Z.ltb_ge in Elt. dsinv SI.
    assert (Hl' : b_last (s_buf S') = b_last (s_buf S) + n)
      by (unfold b_last; rewrite Ebs, Zlength_app, Hnb; reflexivity).
    split; [|lia].
    rewrite E3, Hl' in E5.
    unfold sinv. rewrite E1, E2, E3, E4, E6, E7, E9, E13, E14, Hl'.
    split; [auto|]. split; [auto|]. split; [lia|]. split; [lia|]. split; [auto|].
    split; [rewrite E5; lia|].
    split; [unfold b_last in *; rewrite Ebs; unfold bytes at 1; rewrite map_app; fold (bytes (b_bs (s_buf S)));
            apply good_app; [lia | rewrite Zlength_bytes'; lia | exact G]|].
    refine (conj Nign (conj Hidx (conj Hlc (conj PR (conj HNS (conj Hcnt (conj Hels _))))))).
    unfold rlok, cs in *. rewrite E3, E4, E6, E8. exact RL.
Qed.

Lemma pf_rel_after base m p : pf_rel base m (pf_after base m p).
Proof.
  unfold pf_rel, pf_after, ptr_at, opt_ptr', opt_int'; simpl.
  destruct (hns m), (hne m), (hvs m), (hve m), (inv m); repeat split; auto.
Qed.

Lemma pf_after_same base m p : pf_rel base m p -> pf_after base m p = p.
Proof.
  destruct p as [p1 p2 p3 p4 p5]. unfold pf_rel, pf_after, ptr_at, opt_ptr', opt_int'; simpl.
  intros (H1 & H2 & H3 & H4 & H5).
  destruct (hns m), (hne m), (hvs m), (hve m), (inv m); subst; reflexivity.
Qed.

Lemma pf_rel_set_st base q m p : pf_rel base (set_st q m) p <-> pf_rel base m p.
Proof. reflexivity. Qed.

Lemma sinv_again_pf S m1 :
  sinv S -> 0 < b_last (s_buf S) -> parse_of S = OAgain m1 ->
  sinv (again_state S m1) /\ 0 < b_last (s_buf (again_state S m1)).
Proof.
  intros SI Hl0 EO. destruct (run_out S SI) as (Rg & Rl & Ri & Rc & Ra).
  rewrite EO in Rg, Rl, Ri, Rc. simpl in Rg, Rl, Ri, Rc.
  destruct (Ra m1 EO) as [Ni Hs].
  assert (RL' : rlok (again_state S m1)).
  { pose proof (run_cs S SI) as RC. rewrite EO in RC. simpl in RC.
    pose proof (cs_range S SI) as Hc. pose proof SI as SI'. dsinv SI'. destruct RL as (R0 & R1 & R2).
    unfold rlok, cs in *. unfold again_state, set_pos; simpl. unfold b_last in *.
    rewrite Zlength_bytes' in RC.
    destruct (st m1) eqn:Est1; cbv iota.
    all: try (exfalso; apply Ni; auto; fail).
    1: split; [lia|]; split; [lia|]; destruct (st (s_m S)); lia.
    all: pose proof (good_hns _ _ _ _ _ RC ltac:(congruence) ltac:(congruence)) as Hg;
        destruct (st (s_m S)); split; lia. }
  pose proof SI as SI'. dsinv SI'.
  unfold again_state, set_pos; unfold sinv; unfold b_last in *; simpl.
  split; [|lia].
  split; [auto|]. split; [auto|]. split; [lia|]. split; [lia|]. split; [auto|]. split; [lia|].
  split; [rewrite Zlength_bytes' in Rg; exact Rg|].
  split; [auto|]. split; [auto|]. split; [exact Rc|]. split; [apply pf_rel_after|].
  split; [|split; [auto|split; [auto|exact RL']]].
  intro E. destruct (Hs E) as [Hp ->].
  assert (Q : opt_ptr' (b_base (s_buf S)) (hns (s_m S)) (p_hns (s_pf S)) = p_hns (s_pf S))
    by (pose proof (f_equal p_hns (pf_after_same _ _ _ PR)) as Q; simpl in Q; exact Q).
  rewrite Q.
  destruct (HNS E) as [N | [(a & Ha & Ea) | Z]].
  - left; auto.
  - right; left. exists a. split; [lia|auto].
  - lia.
Qed.

Lemma sinv_done_pf S k m1 :
  sinv S -> 0 < b_last (s_buf S) -> parse_of S = ODone k m1 ->
  sinv (done_state S k m1) /\ 0 < b_last (s_buf (done_state S k m1)).
Proof.
  intros SI Hl0 EO. destruct (run_out S SI) as (Rg & Rl & Ri & Rc & _).
  rewrite EO in Rg, Rl, Ri, Rc. simpl in Rg, Rl, Ri, Rc.
  destruct Rg as (Hk & a & b & c & d & Ea & _ & _ & _ & Hab & H2 & _).
  assert (RL' : rlok (done_state S k m1)).
  { pose proof (run_cs S SI) as RC. rewrite EO in RC. simpl in RC.
    destruct RC as (_ & a' & b' & c' & d' & Ea' & _ & _ & _ & Hab' & H2' & _).
    rewrite Ea in Ea'. injection Ea' as <-.
    pose proof SI as SI'. dsinv SI'. destruct RL as (R0 & R1 & R2).
    rewrite Zlength_bytes' in Hk.
    unfold rlok, cs in *. unfold done_state, parsed, set_pos, line_start; simpl. rewrite Ea. simpl.
    unfold b_last in *. destruct (st (s_m S)); lia. }
  pose proof SI as SI'. dsinv SI'.
  unfold done_state, parsed, set_pos; unfold sinv; unfold b_last in *; simpl.
  rewrite Zlength_bytes' in Hk.
  split; [|lia].
  split; [auto|]. split; [auto|]. split; [lia|]. split; [lia|]. split; [auto|]. split; [lia|].
  split; [split; [exact Rl | exact I]|].
  split; [discriminate|]. split; [auto|]. split; [exact Rc|]. split; [exact (pf_rel_after _ m1 _)|].
  split; [|split; [auto|split; [auto|exact RL']]].
  intros _. right; left. exists a. unfold opt_ptr'. rewrite Ea. split; [lia|reflexivity].
Qed.

(** [sinv_stored] with the two facts its statement lacks: the state is
    [sw_start] (the bytes written are read by [good] otherwise) and the
    count does not wrap. *)
Lemma sinv_stored_start S m1 lv E :
  sinv S -> st (s_m S) = SStart -> s_cnt S < Int64.max_unsigned ->
  0 <= optz (hne m1) < b_last (s_buf S) -> 0 <= optz (hve m1) < b_last (s_buf S) ->
  0 <= e_klen E <= Int64.max_unsigned ->
  sinv (stored_state S m1 lv E) /\ b_last (s_buf (stored_state S m1 lv E)) = b_last (s_buf S).
Proof.
  intros SI Est Hc Hne Hve Hk. pose proof SI as SI'. dsinv SI'.
  destruct G as [Hl _].
  assert (Hz : Zlength (nul_bufs S m1) = Zlength (b_bs (s_buf S))).
  { unfold nul_bufs, b_last in *. rewrite !upd_Znth_Zlength; auto. rewrite upd_Znth_Zlength; lia. }
  unfold stored_state; unfold sinv; unfold b_last in *; simpl. rewrite Hz.
  split; [|reflexivity].
  split; [auto|]. split; [auto|]. split; [lia|]. split; [lia|]. split; [auto|]. split; [lia|].
  split; [unfold good; rewrite Est; split; [exact Hl | exact I]|].
  split; [auto|]. split; [auto|]. split; [exact Hlc|]. split; [exact PR|].
  split; [exact HNS|]. split; [lia|]. split; [|exact RL].
  apply Forall_app. split; auto.
Qed.

Lemma sinv_handler_pf S C : sinv S -> st (s_m S) = SStart -> sinv (set_cf C S).
Proof.
  intros SI Est. pose proof SI as SI'. dsinv SI'. destruct G as [Hl _].
  unfold sinv; simpl.
  split; [auto|]. split; [auto|]. split; [lia|]. split; [lia|]. split; [auto|]. split; [lia|].
  split; [unfold good; rewrite Est; split; [exact Hl | exact I]|].
  exact (conj Nign (conj Hidx (conj Hlc (conj PR (conj HNS (conj Hcnt (conj Hels RL))))))).
Qed.

Lemma done_facts_pf S k m1 :
  sinv S -> parse_of S = ODone k m1 ->
  exists a b c d, hns m1 = Some a /\ hne m1 = Some b /\ hvs m1 = Some c /\ hve m1 = Some d /\
    0 <= a < b /\ b < c <= d /\ d <= k /\ k < b_last (s_buf S) /\
    final (negb (c_au (s_cf S) =? 0)) (bytes (b_bs (s_buf S))) 0 k m1 /\
    0 <= idx m1 < 32 /\ Zlength (lc m1) = 32 /\ Forall (fun z => 0 <= z <= 255) (lc m1).
Proof.
  intros SI EO. destruct (run_out S SI) as (Rg & Rl & Ri & Rc & _).
  rewrite EO in Rg, Rl, Ri, Rc. simpl in Rg, Rl, Ri, Rc.
  destruct Rg as (Hk & F). pose proof F as (a & b & c & d & E1 & E2 & E3 & E4 & H1 & H2 & _).
  rewrite Zlength_bytes' in Hk.
  exists a, b, c, d. unfold b_last. repeat (split; [auto; lia|]). auto.
Qed.

Lemma inval_facts_pf S m1 :
  sinv S -> parse_of S = OInval m1 ->
  exists a d, hns m1 = Some a /\ hve m1 = Some d /\ 0 <= a <= d /\ d < b_last (s_buf S).
Proof.
  intros SI EO. pose proof SI as SI'. dsinv SI'.
  unfold parse_of, prun, parse in EO.
  unfold b_last in *.
  destruct (run_inval (negb (c_au (s_cf S) =? 0)) false (bytes (b_bs (s_buf S))) 0 _
              (b_pos (s_buf S)) (s_m S) m1 ltac:(rewrite Zlength_bytes'; lia)
              ltac:(lia) eq_refl G EO) as (a & d & ?).
  rewrite Zlength_bytes' in H. exists a, d. unfold b_last. intuition lia.
Qed.

Lemma hdone_facts_pf S k m1 :
  sinv S -> parse_of S = OHDone k m1 ->
  exists a, hns m1 = Some a /\ 0 <= a <= k /\ k < b_last (s_buf S).
Proof.
  intros SI EO. destruct (run_out S SI) as (Rg & _).
  rewrite EO in Rg. simpl in Rg. destruct Rg as (Hk & a & E1 & _ & H & _).
  rewrite Zlength_bytes' in Hk. exists a. unfold b_last. repeat split; auto; lia.
Qed.

(** The addition to [r->request_length] does not overflow. *)
Lemma rl_done_pf S k m1 a :
  sinv S -> parse_of S = ODone k m1 -> hns m1 = Some a -> 0 <= s_rl S + (k + 1 - a) <= Int64.max_signed.
Proof.
  intros SI EO Ea. pose proof (run_cs S SI) as RC. rewrite EO in RC. simpl in RC.
  destruct RC as (Hk & a' & b & c & d & Ea' & _ & _ & _ & Hab & H2 & _).
  rewrite Ea in Ea'. injection Ea' as <-.
  pose proof SI as SI'. dsinv SI'. destruct RL as (R0 & R1 & R2).
  rewrite Zlength_bytes' in Hk. unfold b_last in *. lia.
Qed.

Lemma rl_hdone_pf S k m1 a :
  sinv S -> parse_of S = OHDone k m1 -> hns m1 = Some a -> 0 <= s_rl S + (k + 1 - a) <= Int64.max_signed.
Proof.
  intros SI EO Ea. pose proof (run_cs S SI) as RC. rewrite EO in RC. simpl in RC.
  destruct RC as (Hk & a' & Ea' & _ & H & _).
  rewrite Ea in Ea'. injection Ea' as <-.
  pose proof SI as SI'. dsinv SI'. destruct RL as (R0 & R1 & R2).
  rewrite Zlength_bytes' in Hk. unfold b_last in *. lia.
Qed.
