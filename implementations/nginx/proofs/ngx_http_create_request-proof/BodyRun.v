(** * [ngx_http_discard_request_body] on a body that is in the buffer (IV245)

    The function that ends the body of a request whose handler does not read
    it.  Here: a request without [Transfer-Encoding: chunked], with
    [content_length_n = cl], and no more body than the buffer
    [r->header_in] holds behind [pos].

    - [Body], [cells]: the structs at the call;
    - [discard_runs]: every returning call returns NGX_OK; [pos] has moved
      by [cl] bytes ([cl > 0]), or nothing of the request has changed
      ([cl <= 0]); the buffer's bytes are the same.

    The release's own [ngx_http_discard_request_body],
    [ngx_http_discard_request_body_filter] and [ngx_http_test_expect] are
    followed statement by statement; [ngx_event_del_timer] is a premise, of
    which only the places where it writes are said. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem InitRun CreateRun Cells KeepRun Walk.
Import ListNotations.
Local Open Scope Z_scope.

(** The functions of the body's end, as they are called. *)
Record BodyFns (ge : genv) (own : mem -> region -> Prop) (dtimer : fundef) : Prop := mkBodyFns {
  bf_expect : fn_at ge _ngx_http_test_expect (Internal f_ngx_http_test_expect);
  bf_filter : fn_at ge _ngx_http_discard_request_body_filter (Internal f_ngx_http_discard_request_body_filter);
  bf_timer : fn_at ge _ngx_event_del_timer dtimer;
  (** As in [KeepRun.Callees]. *)
  bf_timer_ok m c rev wev v m' : own m (rg c 224) -> own m (rg rev 104) -> Facts m (rg c 224) [(8, Mint64, is rev); (16, Mint64, is wev)] ->
    returns ge dtimer [rev] m v m' -> Frame own nowhere [rgo rev 8 96; rgo wev 0 88] m m' }.

Lemma body_fns ge ready own freq rdev dtimer close : Callees ge ready own freq rdev dtimer close ->
  fn_at ge _ngx_http_test_expect (Internal f_ngx_http_test_expect) ->
  fn_at ge _ngx_http_discard_request_body_filter (Internal f_ngx_http_discard_request_body_filter) -> BodyFns ge own dtimer.
Proof. intros [] X Y. split; assumption. Qed.

(** The request, its connection, the two events, the buffer; the memory
    behind the buffer, and the offsets of [pos] and [last]. *)
Record Body := mkBody { y_r : val; y_c : val; y_rev : val; y_wev : val; y_b : val; y_bb : block; y_os : ptrofs; y_ol : ptrofs; y_w : list int }.

Section Discard.
  Variable y : Body.
  Definition y_req (cl : Z) : list fact :=
    [(984, Mint64, is (y_r y)); (800, Mint64, is Vnullptr); (1148, Mint32, bits0 [3]); (288, Mint64, is Vnullptr); (8, Mint64, is (y_c y));
     (424, Mint64, is (Vlong (Int64.repr cl))); (440, Mint32, bits0 [2]); (96, Mint64, is (y_b y))].
  Definition cells (cl : Z) (op : ptrofs) : list cell :=
    [(rg (y_r y) 1344, y_req cl); (rg (y_c y) 224, [(8, Mint64, is (y_rev y)); (16, Mint64, is (y_wev y))]); (rg (y_rev y) 104, []); (rg (y_wev y) 88, []);
     (rg (y_b y) 80, [(0, Mint64, is (Vptr (y_bb y) op)); (8, Mint64, is (Vptr (y_bb y) (y_ol y)))]);
     (rg (Vptr (y_bb y) (y_os y)) (Z.of_nat (length (y_w y))), bytes_from 0 (y_w y))].
  Record YFits : Prop := mkYFits { yf_r : fits_in (y_r y) 1344; yf_c : fits_in (y_c y) 224; yf_rev : fits_in (y_rev y) 104; yf_wev : fits_in (y_wev y) 88; yf_b : fits_in (y_b y) 80 }.

  Context {TR : Run}.
  Variable ge : genv.
  Variables create palloc pcalloc destroy : fundef.
  Hypothesis U : Unit ge create palloc pcalloc destroy.
  Variable A : Alloc ge create palloc pcalloc.
  Local Notation own := (own _ _ _ _ A).
  Variable dtimer : fundef.
  Hypothesis Bf : BodyFns ge own dtimer.
  Local Notation E := empty_env.
  Local Notation St := (St ge create palloc pcalloc A (fun _ => True)).

  Hypothesis Fy : YFits.

  Lemma expect_runs cl op m K : is_call_cont K -> St (cells cl op) m ->
    Post ge K (fun v m' => v = Vlong Int64.zero /\ m' = m) (Callstate (Internal f_ngx_http_test_expect) [y_r y] K m).
  Proof.
    intros CK HS. destruct Fy as [Fr Fc Fv Fw Fb]. ent f_ngx_http_test_expect. rename m1 into m.
    assert (Hr : le ! _r = Some (y_r y)) by (subst le; reflexivity). ent2.
    cbn [fn_body f_ngx_http_test_expect]. set (F := f_ngx_http_test_expect). unfold cells, y_req in HS.
    assert (End : forall le k, call_cont k = K -> Post ge K (fun v m' => v = Vlong Int64.zero /\ m' = m) (State F (Sreturn (Some (Econst_int (Int.repr 0) tint))) k E le m)).
    { intros le0 k Kk. apply p_return. intros v2 v Ev C. apply const_val in Ev. subst v2. vm_compute in C. injection C as <-. rewrite Kk. apply p_ret. auto. }
    seqs. apply p_set. intros v0 _. temps. seqs. apply p_if. intros _ bz _ _. destruct bz.
    - calc (Vint Int.one). seqs. ifc true. calc (Vint Int.one). seqs. ifc true. apply End. exact (is_call_same K CK).
    - seqs. rdi 0%nat. seqs. calc (Vint Int.one). seqs. ifc true. calc (Vint Int.one). seqs. ifc true. apply End. exact (is_call_same K CK).
  Qed.

  (** The bytes in the buffer: [n] behind [pos], [cl] of them the body. *)
  Variables (op : ptrofs) (n cl : Z).
  Hypothesis Hn : Ptrofs.unsigned (y_ol y) = Ptrofs.unsigned op + n.
  Hypothesis Hm : n <= Int64.max_signed.
  Definition past : ptrofs := Ptrofs.repr (Ptrofs.unsigned op + Z.max 0 cl).

  Lemma filter_runs m K : 0 < cl <= n -> is_call_cont K -> Dj (map fst (cells cl op)) -> St (cells cl op) m ->
    Post ge K (fun v m' => v = Vlong Int64.zero /\ St (cells 0 past) m') (Callstate (Internal f_ngx_http_discard_request_body_filter) [y_r y; y_b y] K m).
  Proof.
    intros Hcl CK D HS. pose proof (Rt ge create palloc pcalloc A) as Rs. destruct Fy as [Fr Fc Fv Fw Fb]. ent f_ngx_http_discard_request_body_filter. rename m1 into m.
    assert (Hr : le ! _r = Some (y_r y)) by (subst le; reflexivity). assert (Hb : le ! _b = Some (y_b y)) by (subst le; reflexivity). ent2.
    cbn [fn_body f_ngx_http_discard_request_body_filter]. set (F := f_ngx_http_discard_request_body_filter). unfold cells, y_req in HS, D. cbn [map fst] in D.
    assert (Bm : Int64.min_signed <= 0) by (vm_compute; discriminate).
    seqs. rdb 0%nat [2]. seqs. ifc false.
    seqs. rdi 4%nat. seqs. rdi 4%nat. seqs. apply p_set. intros v Ev. eapply diff_val in Ev; [|eassumption|eassumption|exact Hn|lia]. subst v. know. seqs.
    rdi 0%nat. seqs. apply p_if. intros v bz Ev Bv. eapply gt_val in Ev; [|eassumption|eassumption|lia|lia|exact Bv]. first [subst bz|subst bz1]. clear Bv v.
    assert (Pp : past = Ptrofs.repr (Ptrofs.unsigned op + cl)) by (unfold past; rewrite Z.max_r by lia; reflexivity).
    destruct (zlt cl n) as [L|L].
    - seqs. rdi 4%nat. seqs. rdi 0%nat. seqs. wrn D Rs 4%nat (is (Vptr (y_bb y) past)).
      { intros v2 v Ev C. eapply plus_val in Ev; [|eassumption|eassumption|lia]. subst v2. destruct (cast_kept _ _ _ _ _ _ _ C) as [-> Lr]. rewrite Pp. exact Lr. }
      seqs. wrn D Rs 0%nat (is (Vlong (Int64.repr 0))).
      { intros v2 v Ev C. apply const_val in Ev. subst v2. vm_compute in C. injection C as <-. reflexivity. }
      seqs. apply p_return. intros v2 v Ev C. apply const_val in Ev. subst v2. vm_compute in C. injection C as <-. cbn [call_cont]. rewrite (is_call_same K CK). apply p_ret.
      split; [reflexivity|]. unfold cells, y_req. weak HS.
    - assert (cl = n) by lia. subst n. seqs. rdi 4%nat. seqs. wrn D Rs 4%nat (is (Vptr (y_bb y) past)).
      { intros v2 v Ev C. eapply temp_val in Ev; [|eassumption]. subst v2. destruct (cast_kept _ _ _ _ _ _ _ C) as [-> Lr]. rewrite Pp, <- Hn, Ptrofs.repr_unsigned. exact Lr. }
      seqs. rdi 0%nat. seqs. wrn D Rs 0%nat (is (Vlong (Int64.repr 0))).
      { intros v2 v Ev C. assert (v2 = Vlong (Int64.sub (Int64.repr cl) (Int64.repr cl))) as -> by (eapply expr_det; [exact Ev|ev; reflexivity]).
        rewrite Int64.sub_idem in C. vm_compute in C. injection C as <-. reflexivity. }
      seqs. apply p_return. intros v2 v Ev C. apply const_val in Ev. subst v2. vm_compute in C. injection C as <-. cbn [call_cont]. rewrite (is_call_same K CK). apply p_ret.
      split; [reflexivity|]. unfold cells, y_req. weak HS.
  Qed.

  Theorem discard_runs m K : cl <= n -> Int64.min_signed <= cl -> 0 <= n -> is_call_cont K -> Dj (map fst (cells cl op)) -> St (cells cl op) m ->
    Post ge K (fun v m' => v = Vlong Int64.zero /\ St (cells (Z.min 0 cl) past) m') (Callstate (Internal f_ngx_http_discard_request_body) [y_r y] K m).
  Proof.
    intros Hcl Hlo Hn0 CK D HS. pose proof HS as HS0. pose proof Fy as Fy0. destruct Fy as [Fr Fc Fv Fw Fb]. ent f_ngx_http_discard_request_body. rename m1 into m.
    assert (Hr : le ! _r = Some (y_r y)) by (subst le; reflexivity). ent2.
    cbn [fn_body f_ngx_http_discard_request_body]. set (F := f_ngx_http_discard_request_body). pose proof D as D0. unfold cells, y_req in HS, D. cbn [map fst] in D.
    seqs. rdi 0%nat. seqs. apply p_if. intros vt bz0 Ev Bv. eapply ne_test in Ev; [|eassumption|eassumption|exact (fits_0 _ _ Fr ltac:(lia))|exact (fits_0 _ _ Fr ltac:(lia))|exact Bv].
    destruct Ev as [Eb _]. rewrite (Eb eq_refl). clear Eb Bv vt.
    seqs. rdb 0%nat [3]. seqs. calc (Vint Int.zero). seqs. ifc false. seqs. rdi 0%nat. seqs. calc (Vint Int.zero). seqs. ifc false.
    (* ngx_http_test_expect(r) *)
    seqs. apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (bf_expect _ _ _ Bf) Ef Ff) as ->. clear Ef Ff vf.
    eapply args1 in Ea; [|eassumption]. subst args. apply p_use; [cbn [ksize]; lia|]. intros v1 m2 R. eapply expect_runs in R; [|exact I|exact HS0]. destruct R as [-> ->].
    cbn [set_opttemp]. know. seqs. ifc false.
    seqs. rdi 0%nat. seqs. rdi 1%nat. seqs. apply p_set. intros vt _. temps. seqs.
    match goal with |- Post _ _ _ (State _ _ ?k0 _ _ _) => set (kk := k0) end.
    assert (Rest : forall l2 m2, l2 ! _r = Some (y_r y) -> St (cells cl op) m2 -> Post ge K (fun v m' => v = Vlong Int64.zero /\ St (cells (Z.min 0 cl) past) m') (State F Sskip kk E l2 m2)).
    2: { apply p_if. intros _ bz _ _. destruct bz; [|apply Rest; assumption].
         apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
         pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (bf_timer _ _ _ Bf) Ef Ff) as ->. clear Ef Ff vf.
         eapply args1 in Ea; [|eassumption]. subst args. apply p_use; [subst kk; cbn [ksize]; lia|]. intros vt4 mt4 R. apply (call_fd _ _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
         destruct (st_nth _ _ _ _ _ _ _ _ 1 _ _ HS eq_refl) as [Oc Lc]. destruct (st_nth _ _ _ _ _ _ _ _ 2 _ _ HS eq_refl) as [Ov _].
         eapply (bf_timer_ok _ _ _ Bf _ (y_c y) _ (y_wev y)) in R; [|exact Oc|exact Ov|exact Lc].
         cbn [set_opttemp]. apply Rest; [assumption|]. eapply st_frame; [exact HS0|exact D0|exact R|exact I|apply Forall_forall; intros x _; apply apart_nowhere|].
         apply Forall_cons; [pl 2%nat 8 96|apply Forall_cons; [pl 3%nat 0 88|apply Forall_nil]]. }
    clear HS HS0 m. repeat match goal with H : _ ! _ = Some _ |- _ => clear H end. intros l2 m Hr HS0. pose proof HS0 as HS. unfold cells, y_req in HS. subst kk.
    assert (Ret0 : forall le m k, call_cont k = K -> St (cells (Z.min 0 cl) past) m -> Post ge K (fun v m' => v = Vlong Int64.zero /\ St (cells (Z.min 0 cl) past) m') (State F (Sreturn (Some (Econst_int (Int.repr 0) tint))) k E le m)).
    { intros ? ? ? Kk H. apply p_return. intros v2 v Ev C. apply const_val in Ev. subst v2. vm_compute in C. injection C as <-. rewrite Kk. apply p_ret. auto. }
    pose proof (is_call_same K CK) as Kk.
    seqs. rdi 0%nat. seqs. apply p_if. intros v bz1 Ev Bv. eapply le_val in Ev; [|eassumption|lia|exact Bv]. first [subst bz|subst bz1]. clear Bv v.
    destruct (zlt 0 cl) as [L|L].
    2: { seqs. rdb 0%nat [2]. seqs. calc (Vint Int.one). seqs. ifc true. apply Ret0; [exact Kk|]. rewrite Z.min_r by lia.
         replace past with op by (unfold past; rewrite Z.max_l by lia; rewrite Z.add_0_r, Ptrofs.repr_unsigned; reflexivity). exact HS0. }
    calc (Vint Int.zero). seqs. ifc false. seqs. rdi 0%nat. seqs. rdi 4%nat. seqs. rdi 0%nat. seqs. rdi 4%nat. seqs.
    apply p_set. intros v Ev. eapply diff_val in Ev; [|eassumption|eassumption|exact Hn|lia]. subst v. know. seqs.
    apply p_if. intros v bz2 Ev Bv. eapply temp_val in Ev; [|eassumption]. subst v.
    assert (bz2 = true) as ->. { cbn in Bv. injection Bv as <-. pose proof (Int64.eq_spec (Int64.repr n) Int64.zero) as Q. destruct (Int64.eq _ _); [|reflexivity].
      apply (f_equal Int64.unsigned) in Q. change Int64.max_signed with 9223372036854775807 in Hm. rewrite Int64.unsigned_repr in Q by (change Int64.max_unsigned with 18446744073709551615; lia). change (Int64.unsigned Int64.zero) with 0 in Q. lia. }
    clear Bv. calc (Vint Int.one). seqs. ifc true. seqs. rdi 0%nat. seqs.
    (* ngx_http_discard_request_body_filter(r, r->header_in) *)
    apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (bf_filter _ _ _ Bf) Ef Ff) as ->. clear Ef Ff vf.
    assert (args = [y_r y; y_b y]) as ->.
    { inv Ea. match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => eapply args1 in H; [|eassumption]; subst end.
      match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => eapply temp_val in H; [|eassumption]; subst end.
      match goal with H : sem_cast _ _ _ _ = Some _ |- _ => apply cast_ptr in H; subst end. reflexivity. }
    apply p_use; [cbn [ksize]; lia|]. intros v1 m2 R. eapply filter_runs in R; [|lia|exact I|exact D0|exact HS0]. destruct R as [-> HS1]. clear HS HS0.
    pose proof HS1 as HS. unfold cells, y_req in HS. cbn [set_opttemp]. know. seqs. calc (Vlong Int64.zero). seqs. ifc false. seqs. rdi 0%nat. seqs. ifc true.
    apply Ret0; [exact Kk|]. rewrite Z.min_l by lia. exact HS1.
  Qed.
End Discard.
