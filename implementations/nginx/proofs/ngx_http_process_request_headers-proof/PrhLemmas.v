(** * ngx_http_process_request_headers: facts about the model

    - [parse_link]: the call of ngx_http_parse_header_line as its contract
      ([Verif_header.ngx_http_parse_header_line_spec], from the C fields of
      [*r]) gives the model's [parse_of] and leaves [*r] and [b->pos] as
      [after] says;
    - [sinv_*]: the loop's state invariant [sinv] is kept by every step that
      goes on to the next iteration;
    - [done_facts], [inval_facts]: the offsets of the line the function uses. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs.
From NginxFV Require Verif_header.
From NginxFV Require Import PrhLemmas_run PrhLemmas_sinv.
Local Open Scope Z_scope.

(** ** The call of the parser *)

(** The fields of [*r] the parser's contract holds, for a state. *)
Definition pre_of (S : rs) : @reptype PH.CompSpecs PH.treq :=
  let m := s_m S in let p := s_pf S in
  prefix nullval (p_inv p) (vl (pst_code (st m))) (vl (hsh m)) (vl (idx m)) (map vb (lc m))
    (p_hns p) (p_hne p) (p_hvs p) (p_hve p).

(** The arguments of the contract, from the C fields. *)
Definition c_fx (S : rs) : Verif_header.fixed :=
  let p := s_pf S in Verif_header.Fx nullval (p_inv p) (p_hns p) (p_hne p) (p_hvs p) (p_hve p).
Definition c_lc (m : pm) : list byte := map Byte.repr (lc m).
Definition c_phl (S : rs) : out :=
  let B := s_buf S in let m := s_m S in
  Verif_header.phl (b_bs B) (b_pos B) (c_au (s_cf S)) (c_fx S) (st m) (hsh m mod 2 ^ 64)
    (idx m) (c_lc m) (optz (hns m)).

Lemma pre_of_eq S :
  sinv S ->
  Verif_header.req_rep (c_fx S) (b_base (s_buf S)) (pst_code (st (s_m S)))
    (hsh (s_m S) mod 2 ^ 64) (idx (s_m S))
    (init (st (s_m S)) (hsh (s_m S) mod 2 ^ 64) (idx (s_m S)) (bytes (c_lc (s_m S)))
       (optz (hns (s_m S)))) = pre_of S.
Proof.
  intros SI. pose proof SI as SI'. dsinv SI'. destruct G as [Hl G'].
  destruct PR as (P1 & _).
  unfold Verif_header.req_rep, pre_of, prefix, c_fx, init, c_lc.
  rewrite bytes_repr by exact Hlc.
  rewrite (repr_mod64 (hsh (s_m S) mod 2 ^ 64) (hsh (s_m S)) (Zmod_mod (hsh (s_m S)) M64)).
  destruct (st (s_m S)) eqn:Est; simpl; try reflexivity.
  destruct G' as (a & Ea & _). rewrite Ea in P1 |- *. simpl in P1 |- *. rewrite <- P1. reflexivity.
Qed.

Lemma parse_link S :
  sinv S -> 0 < b_last (s_buf S) ->
  ret_code (c_phl S) = ret_code (parse_of S) /\
  Verif_header.req_rep (c_fx S) (b_base (s_buf S))
    (Verif_header.out_state (c_phl S) (st (s_m S)))
    (Verif_header.out_hash (c_phl S) (hsh (s_m S) mod 2 ^ 64))
    (Verif_header.out_idx (c_phl S) (idx (s_m S))) (out_m (c_phl S)) =
    pre_of (after S (parse_of S)) /\
  Verif_header.out_pos (c_phl S) (b_pos (s_buf S)) (b_last (s_buf S)) =
    b_pos (s_buf (after S (parse_of S))) /\
  s_buf (after S (parse_of S)) = set_pos (b_pos (s_buf (after S (parse_of S)))) (s_buf S) /\
  s_cf (after S (parse_of S)) = s_cf S /\ s_rl (after S (parse_of S)) = s_rl S /\
  s_cnt (after S (parse_of S)) = s_cnt S /\ s_ling (after S (parse_of S)) = s_ling S /\
  s_hst (after S (parse_of S)) = s_hst S /\ s_lv (after S (parse_of S)) = s_lv S /\
  s_els (after S (parse_of S)) = s_els S.
Proof.
  intros SI Hl0. pose proof SI as SI'. dsinv SI'.
  pose proof G as [Hl G'].
  set (au := negb (c_au (s_cf S) =? 0)).
  set (m := s_m S) in *. set (B := s_buf S) in *. set (p := s_pf S) in *.
  assert (HF : parse au false (bytes (b_bs B)) (b_pos B) (hmod m) =
               out_map (fill (hmod m)) (c_phl S)).
  { unfold c_phl, au. rewrite <- is_up_null.
    change nullval with (Verif_header.f_up (c_fx S)). fold m. fold B.
    apply phl_fill.
    - unfold b_last in Hpos. lia.
    - unfold c_lc; rewrite Zlength_map; exact Hl.
    - intro E. rewrite E in G'. destruct G' as (a & Ea & Ha & _). rewrite Ea. simpl. lia.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - unfold c_lc. rewrite bytes_repr by exact Hlc. reflexivity.
    - intro E. rewrite E in G'. destruct G' as (a & Ea & _). unfold hmod; simpl. rewrite Ea. reflexivity. }
  pose proof (run_hrel au false (bytes (b_bs B)) (skipn (Z.to_nat (b_pos B)) (bytes (b_bs B)))
                (b_pos B) m (hmod m) (hrel_hmod m)) as HR.
  change (run au false (bytes (b_bs B)) (b_pos B) (skipn (Z.to_nat (b_pos B)) (bytes (b_bs B))) m)
    with (parse_of S) in HR.
  change (run au false (bytes (b_bs B)) (b_pos B) (skipn (Z.to_nat (b_pos B)) (bytes (b_bs B))) (hmod m))
    with (parse au false (bytes (b_bs B)) (b_pos B) (hmod m)) in HR.
  rewrite HF in HR.
  destruct PR as (P1 & P2 & P3 & P4 & P5).
  destruct (c_phl S) as [m1'|k m1'|k m1'|m1'] eqn:EP;
  destruct (parse_of S) as [m1|k' m1|k' m1|m1] eqn:EO; simpl in HR; try contradiction;
  try (destruct HR as [<- HR]);
  destruct HR as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9);
  simpl after; unfold pre_of, prefix, Verif_header.req_rep, again_state, parsed, parsedH, parsedI,
    set_par, set_buf, set_pos, pf_after; simpl.
  all: change (st (fill (hmod m) m1')) with (st m1') in E1;
    change (idx (fill (hmod m) m1')) with (idx m1') in E2;
    change (lc (fill (hmod m) m1')) with (lc m1') in E3;
    change (inv (fill (hmod m) m1')) with (eff (inv m1') (inv m)) in E4;
    change (hns (fill (hmod m) m1')) with (eff (hns m1') (hns m)) in E5;
    change (hne (fill (hmod m) m1')) with (eff (hne m1') (hne m)) in E6;
    change (hvs (fill (hmod m) m1')) with (eff (hvs m1') (hvs m)) in E7;
    change (hve (fill (hmod m) m1')) with (eff (hve m1') (hve m)) in E8;
    change (hsh (fill (hmod m) m1')) with (hsh m1') in E9;
    fold B; fold p; fold m;
    rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8;
    rewrite <- (int_eq _ _ _ P5), <- (ptr_eq _ _ _ _ P1), <- (ptr_eq _ _ _ _ P2),
      <- (ptr_eq _ _ _ _ P3), <- (ptr_eq _ _ _ _ P4).
  all: try rewrite (repr_mod64 (hsh m1) (hsh m1') E9).
  all: try rewrite (repr_mod64 (hsh m mod 2 ^ 64) (hsh m) (Zmod_mod (hsh m) M64)).
  all: try rewrite (repr_mod64 (hsh m mod Z.pow_pos 2 64) (hsh m) (Zmod_mod (hsh m) (Z.pow_pos 2 64))).
  all: repeat split; try reflexivity.
  clearbody B. destruct B; reflexivity.
Qed.

(** The facts the contract's precondition needs. *)
Lemma parse_pre S :
  sinv S -> 0 < b_last (s_buf S) ->
  Zlength (c_lc (s_m S)) = 32 /\ 0 <= hsh (s_m S) mod 2 ^ 64 <= Int64.max_unsigned /\
  0 <= idx (s_m S) <= Int64.max_unsigned /\
  (st (s_m S) = SName -> 0 <= idx (s_m S) < 32 /\
     p_hns (s_pf S) = offset_val (optz (hns (s_m S))) (b_base (s_buf S)) /\
     0 <= optz (hns (s_m S)) <= b_pos (s_buf S)) /\
  map vb (lc (s_m S)) = map vb (bytes (c_lc (s_m S))).
Proof.
  intros SI _. pose proof SI as SI'. dsinv SI'.
  pose proof G as [Hl G'].
  unfold c_lc. rewrite bytes_repr by exact Hlc.
  split; [rewrite Zlength_map; exact Hl|].
  split; [pose proof (Z.mod_pos_bound (hsh (s_m S)) (2 ^ 64) ltac:(lia)); rep_lia|].
  split; [rep_lia|].
  split; [|reflexivity].
  intro E. rewrite E in G'. destruct G' as (a & Ea & Ha & _).
  destruct PR as (P1 & _). rewrite Ea in P1 |- *. simpl in P1 |- *.
  split; [lia|]. split; [exact P1|lia].
Qed.

(** ** The state invariant *)

Lemma sinv_alloc S S' : sinv S -> full S -> alloc_ok S S' -> sinv S'.
Proof.
  intros SI _ A. destruct (st (s_m S)) eqn:Est.
  1: { unfold alloc_ok in A. destruct A as (Q1&Q2&Q3&Q4&E1&E2&E3&E4&E5&E6&E7&Erc&A).
       rewrite Est in A. destruct A as (Ebs&Epos&Em&Epf).
       eapply sinv_alloc_start_trim; eauto. }
  all: apply (sinv_alloc_nonstart S S' SI A); congruence.
Qed.

Lemma sinv_read S n nb S' :
  sinv S -> read_ok S n nb S' -> n <> NGX_AGAIN -> n <> NGX_ERROR ->
  sinv S' /\ 0 < b_last (s_buf S').
Proof.
  exact (sinv_read_pf S n nb S').
Qed.

Lemma sinv_again S m1 :
  sinv S -> 0 < b_last (s_buf S) -> parse_of S = OAgain m1 ->
  sinv (again_state S m1) /\ 0 < b_last (s_buf (again_state S m1)).
Proof.
  exact (sinv_again_pf S m1).
Qed.

Lemma sinv_done S k m1 :
  sinv S -> 0 < b_last (s_buf S) -> parse_of S = ODone k m1 ->
  sinv (done_state S k m1) /\ 0 < b_last (s_buf (done_state S k m1)).
Proof.
  exact (sinv_done_pf S k m1).
Qed.

Lemma sinv_stored S m1 lv E :
  sinv S -> st (s_m S) = SStart -> s_cnt S < Int64.max_unsigned ->
  0 <= optz (hne m1) < b_last (s_buf S) -> 0 <= optz (hve m1) < b_last (s_buf S) ->
  0 <= e_klen E <= Int64.max_unsigned ->
  sinv (stored_state S m1 lv E) /\ b_last (s_buf (stored_state S m1 lv E)) = b_last (s_buf S).
Proof. exact (sinv_stored_start S m1 lv E). Qed.

Lemma sinv_handler S C : sinv S -> st (s_m S) = SStart -> sinv (set_cf C S).
Proof.
  exact (sinv_handler_pf S C).
Qed.

Lemma sinv_set_h S H : sinv S -> sinv (set_h H S).
Proof. intro X. exact X. Qed.

Lemma sinv_set_els S els :
  sinv S -> Forall (fun E => 0 <= e_klen E <= Int64.max_unsigned) els -> sinv (set_els els S).
Proof.
  intros X F. unfold sinv in *. cbn [set_els s_buf s_m s_pf s_cf s_cnt s_els] in *.
  destruct X as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & _ & A15).
  repeat (split; [assumption|]). exact A15.
Qed.

Lemma klen_set_next els0' els0 :
  map (set_next nullval) els0' = map (set_next nullval) els0 ->
  Forall (fun E => 0 <= e_klen E <= Int64.max_unsigned) els0 ->
  Forall (fun E => 0 <= e_klen E <= Int64.max_unsigned) els0'.
Proof.
  intros Em F.
  assert (M : map e_klen els0' = map e_klen els0).
  { apply (f_equal (map e_klen)) in Em. rewrite !map_map in Em. exact Em. }
  rewrite Forall_forall in *. intros x Hx.
  assert (In (e_klen x) (map e_klen els0)) as Hm by (rewrite <- M; apply in_map; auto).
  apply list_in_map_inv in Hm as (y & Ey & Hy). rewrite Ey. apply F; auto.
Qed.

Lemma h_step_cnt0 off S els0 E S' :
  h_step off S els0 E S' -> h_step off (set_cnt 0 S) els0 E (set_cnt 0 S').
Proof.
  intros (els0' & nx & H' & C & -> & A & B & D).
  exists els0', nx, H', C. split; [reflexivity|]. split; [exact A|]. split; [exact B|]. exact D.
Qed.

(** After NGX_OK from a handler. *)
Lemma sinv_hstep off S els0 E S' :
  sinv S -> st (s_m S) = SStart -> s_els S = els0 ++ [E] -> h_step off S els0 E S' -> sinv S'.
Proof.
  intros X Est Ee (els0' & nx & H' & C & -> & Em & _ & _).
  apply sinv_set_h. apply sinv_handler; [| exact Est]. apply sinv_set_els; [exact X|].
  pose proof X as X'. unfold sinv in X'.
  destruct X' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F & _).
  rewrite Ee in F. apply Forall_app in F as [F0 F1].
  apply Forall_app. split; [eapply klen_set_next; eauto|].
  inversion F1; subst. constructor; auto.
Qed.

(** ** The line's offsets *)

(** NGX_OK: [a = header_name_start < b = header_name_end < c = header_start
    <= d = header_end <= k < last], the name ends at the ':' at [b], and
    [namefacts]. *)
Lemma done_facts S k m1 :
  sinv S -> parse_of S = ODone k m1 ->
  exists a b c d, hns m1 = Some a /\ hne m1 = Some b /\ hvs m1 = Some c /\ hve m1 = Some d /\
    0 <= a < b /\ b < c <= d /\ d <= k /\ k < b_last (s_buf S) /\
    final (negb (c_au (s_cf S) =? 0)) (bytes (b_bs (s_buf S))) 0 k m1 /\
    0 <= idx m1 < 32 /\ Zlength (lc m1) = 32 /\ Forall (fun z => 0 <= z <= 255) (lc m1).
Proof.
  exact (done_facts_pf S k m1).
Qed.

(** NGX_HTTP_PARSE_INVALID_HEADER: [header_name_start <= header_end] in
    the buffer's bytes. *)
Lemma inval_facts S m1 :
  sinv S -> parse_of S = OInval m1 ->
  exists a d, hns m1 = Some a /\ hve m1 = Some d /\ 0 <= a <= d /\ d < b_last (s_buf S).
Proof.
  exact (inval_facts_pf S m1).
Qed.

(** NGX_HTTP_PARSE_HEADER_DONE. *)
Lemma hdone_facts S k m1 :
  sinv S -> parse_of S = OHDone k m1 ->
  exists a, hns m1 = Some a /\ 0 <= a <= k /\ k < b_last (s_buf S).
Proof.
  exact (hdone_facts_pf S k m1).
Qed.

(** [r->request_length += r->header_in->pos - r->header_name_start] does
    not overflow. *)
Lemma rl_hdone S k m1 a : sinv S -> parse_of S = OHDone k m1 -> hns m1 = Some a -> 0 <= s_rl S + (k + 1 - a) <= Int64.max_signed.
Proof. exact (rl_hdone_pf S k m1 a). Qed.

Lemma rl_done S k m1 a : sinv S -> parse_of S = ODone k m1 -> hns m1 = Some a -> 0 <= s_rl S + (k + 1 - a) <= Int64.max_signed.
Proof. exact (rl_done_pf S k m1 a). Qed.
