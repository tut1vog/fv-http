(** * [ngx_http_copy_pipelined_header]: the bytes behind a body that was read into a buffer of its own (IV246-IV248)

    The body reader of nginx may read past the body, into [buf], a buffer
    that is not [r->header_in].  At the end it calls this function, which
    appends what is left of [buf] to [r->header_in], or, if there is no room,
    makes [r->header_in] another buffer: the first of [hc->free], or a new
    one; its link becomes the first of [hc->busy].

    - [CopyFns]: the callees; [memcpy] is known by the C standard's
      description: the bytes of one object are copied to another, and
      nothing else is written;
    - [copy_nothing]: [buf] is [r->header_in], or it is used up;
    - [copy_room]: the bytes follow the ones in [r->header_in];
    - [copy_free], [copy_new]: the bytes are all that the new
      [r->header_in] holds.  What the old one still held is not copied: so
      the function relies on [pos == last] there;
    - in each case NGX_ERROR is the other result, for an allocation that
      failed or for bytes that do not fit in the large buffer. *)

From Stdlib Require Import List Permutation ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem InitRun CreateRun Cells KeepRun Walk.
Import ListNotations.
Local Open Scope Z_scope.

Notation tch := (Tstruct _ngx_chain_s noattr).

Record CopyFns (ge : genv) (own : mem -> region -> Prop) (memcpy : fundef) : Prop := mkCopyFns {
  cf_temp : fn_at ge _ngx_create_temp_buf (Internal f_ngx_create_temp_buf);
  cf_chain : fn_at ge _ngx_alloc_chain_link (Internal f_ngx_alloc_chain_link);
  cf_memcpy : fn_at ge _memcpy memcpy;
  cf_memcpy_ok m x y bd od bs os n v m' : own m x -> own m y -> apart x y -> 0 <= n <= Int64.max_signed ->
    Ptrofs.unsigned od + n <= Ptrofs.max_unsigned -> Ptrofs.unsigned os + n <= Ptrofs.max_unsigned ->
    (forall i, 0 <= i < n -> inr x bd (Ptrofs.unsigned od + i)) -> (forall i, 0 <= i < n -> inr y bs (Ptrofs.unsigned os + i)) ->
    returns ge memcpy [Vptr bd od; Vptr bs os; Vlong (Int64.repr n)] m v m' ->
    Frame own nowhere [(bd, Ptrofs.unsigned od, n)] m m' /\
    forall i z, 0 <= i < n -> Mem.load Mint8unsigned m bs (Ptrofs.unsigned os + i) = Some z -> Mem.load Mint8unsigned m' bd (Ptrofs.unsigned od + i) = Some z }.

Section Copy.
  Context {TR : Run}.
  Variable ge : genv.
  Variables create palloc pcalloc destroy : fundef.
  Hypothesis U : Unit ge create palloc pcalloc destroy.
  Variable A : Alloc ge create palloc pcalloc.
  Local Notation own := (own _ _ _ _ A).
  Local Notation pool := (pool _ _ _ _ A).
  Variable memcpy : fundef.
  Hypothesis Cf : CopyFns ge own memcpy.
  Local Notation E := empty_env.
  Local Notation Sta := (St ge create palloc pcalloc A).
  Local Notation St := (Sta (fun _ => True)).

  (** The request, the body's buffer; its bytes [u], from [sp] in the block
      [bs]. *)
  Variables (r buf : val) (bs : block) (sp : ptrofs) (u : list int).
  Local Notation n := (Z.of_nat (length u)).
  Hypothesis Fr : fits_in r 1344.
  Hypothesis Fu : fits_in buf 80.
  Hypothesis Hn : 0 < n <= Int64.max_signed.
  Hypothesis Hsp : Ptrofs.unsigned sp + n <= Ptrofs.max_unsigned.
  Local Notation F := f_ngx_http_copy_pipelined_header.
  Definition s_tail : statement := Eval cbv [snds fn_body F] in snds 4 (fn_body F).
  Local Notation c_src := (rg (Vptr bs sp) n, bytes_from 0 u).

  (** [r->header_in] is [b], which holds [z] in a room of [N] bytes. *)
  Definition Holds (b : val) (bd : block) (dp : ptrofs) (N : Z) (z : list int) : list cell :=
    [(rg r 1344, [(96, Mint64, is b)]); (rg b 80, [(0, Mint64, is (Vptr bd dp)); (8, Mint64, is (Vptr bd (Ptrofs.repr (Ptrofs.unsigned dp + Z.of_nat (length z)))))]);
     (rg (Vptr bd dp) N, bytes_from 0 z)].

  Lemma ret0 K k le m (P : val -> mem -> Prop) : call_cont k = K -> P (Vlong Int64.zero) m -> Post ge K P (State F (Sreturn (Some (Econst_int (Int.repr 0) tint))) k E le m).
  Proof. intros Kk H. apply p_return. intros v2 v Ev C. apply const_val in Ev. subst v2. vm_compute in C. injection C as <-. rewrite Kk. apply p_ret. exact H. Qed.
  Lemma ret1 K k le m (P : val -> mem -> Prop) : call_cont k = K -> P (Vlong (Int64.repr (-1))) m -> Post ge K P (State F (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))) k E le m).
  Proof. intros Kk H. apply p_return. intros v2 v Ev C. rewrite (neg1_val _ _ _ _ _ Ev C), Kk. apply p_ret. exact H. Qed.

  Lemma post_imp K (P Q : val -> mem -> Prop) s : (forall v m, P v m -> Q v m) -> Post ge K P s -> Post ge K Q s.
  Proof. intros I H v m R. exact (I _ _ (H v m R)). Qed.

  (** ** The copy itself (IV247) *)

  Lemma tail_runs b bd dp dl N uo X le m k K : is_call_cont K -> call_cont k = K -> (ksize K <= ksize k)%nat ->
    let ws := (rg r 1344, [(96, Mint64, is b)]) :: (rg b 80, [(0, Mint64, is (Vptr bd dp)); (8, Mint64, is (Vptr bd dl))]) :: (rg buf 80, [(0, Mint64, is (Vptr bs sp))]) ::
      (rg (Vptr bd dp) N, bytes_from 0 uo) :: c_src :: X in
    fits_in b 80 -> fits_in (Vptr bd dp) N -> Ptrofs.unsigned dl = Ptrofs.unsigned dp + Z.of_nat (length uo) -> Z.of_nat (length uo) + n <= N ->
    Dj (map fst ws) -> St ws m -> le ! _r = Some r -> le ! _b = Some b -> le ! _buf = Some buf -> le ! _n = Some (Vlong (Int64.repr n)) ->
    Post ge K (fun v m' => v = Vlong Int64.zero /\ St (Holds b bd dp N (uo ++ u) ++ X) m') (State F s_tail k E le m).
  Proof.
    intros CK Kk Ks ws Fb Fd Hl HN D HS Hr Hb Hbuf Hnn. subst ws. pose proof (Rt ge create palloc pcalloc A) as Rs. pose proof D as D0. cbn [map fst] in D. unfold s_tail. cbn [fits_in] in Fd.
    set (L := Z.of_nat (length uo)) in *. pose proof (Ptrofs.unsigned_range dp).
    seqs. rdi 1%nat. seqs. rdi 2%nat. seqs. callee (cf_memcpy _ _ _ Cf).
    assert (args = [Vptr bd dl; Vptr bs sp; Vlong (Int64.repr n)]) as ->.
    { repeat match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
      repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => eapply temp_val in H; [|eassumption]; subst end.
      repeat match goal with H : sem_cast _ (typeof (Etempvar _ (tptr _))) _ _ = Some _ |- _ => apply cast_ptr in H; subst end.
      match goal with H : sem_cast _ (typeof (Etempvar _ tulong)) _ _ = Some _ |- _ => apply cast_long in H; subst end. reflexivity. }
    apply p_use; [cbn [ksize]; lia|]. intros v1 m1 R. apply (call_fd _ _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
    destruct (st_nth _ _ _ _ _ _ _ _ 3 _ _ HS eq_refl) as [Od Ld]. destruct (st_nth _ _ _ _ _ _ _ _ 4 _ _ HS eq_refl) as [Os Ls].
    pose proof (dj_nth _ D0 3 4 _ _ ltac:(lia) eq_refl eq_refl) as Ap. cbn [fst] in Ap.
    destruct (cf_memcpy_ok _ _ _ Cf _ _ _ bd dl bs sp n _ _ Od Os Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros i Hi; cbn; lia) ltac:(intros i Hi; cbn; lia) R) as [Fm Cp].
    assert (HS1 : St ((rg r 1344, [(96, Mint64, is b)]) :: (rg b 80, [(0, Mint64, is (Vptr bd dp)); (8, Mint64, is (Vptr bd dl))]) :: (rg buf 80, [(0, Mint64, is (Vptr bs sp))]) ::
      (rg (Vptr bd dp) N, bytes_from 0 uo) :: c_src :: X) m1).
    { eapply st_frame; [exact HS|exact D0|exact Fm|exact I|apply Forall_forall; intros x _; apply apart_nowhere|]. apply Forall_cons; [|apply Forall_nil].
      exists 3%nat, (Vptr bd dp), N, (bytes_from 0 uo), L, n. split; [reflexivity|]. split; [cbn [rgo]; rewrite Hl; reflexivity|]. split; [lia|]. split; [lia|].
      apply Forall_forall. intros g Ig. destruct (bytes_at _ _ _ Ig) as (j & z & N0 & ->). left. cbn [size_chunk]. assert (j < length uo)%nat by (apply nth_error_Some; congruence). lia. }
    assert (HS2 : St ((rg r 1344, [(96, Mint64, is b)]) :: (rg b 80, [(0, Mint64, is (Vptr bd dp)); (8, Mint64, is (Vptr bd dl))]) :: (rg buf 80, [(0, Mint64, is (Vptr bs sp))]) ::
      (rg (Vptr bd dp) N, bytes_from 0 (uo ++ u)) :: c_src :: X) m1).
    { destruct HS1 as [_ HS1]. split; [exact I|]. do 3 (constructor; [exact (Forall_inv HS1)|]; apply Forall_inv_tail in HS1). pose proof (Forall_inv HS1) as [O1 F1]. constructor; [|exact (Forall_inv_tail HS1)].
      cbn [fst snd] in *. split; [exact O1|]. unfold Facts. rewrite bytes_app, Forall_app. split; [exact F1|]. apply Forall_forall. intros g Ig.
      destruct (bytes_at _ _ _ Ig) as (j & z & N0 & ->). assert (j < length u)%nat by (apply nth_error_Some; congruence). fold L.
      cbn. split; [lia|]. split; [lia|]. exists (Vint z). split; [|reflexivity]. replace (Ptrofs.unsigned dp + (L + Z.of_nat j)) with (Ptrofs.unsigned dl + Z.of_nat j) by lia. apply Cp; [lia|].
      assert (I0 : In (0 + Z.of_nat j, Mint8unsigned, is (Vint z)) (bytes_from 0 u)).
      { clear - N0. revert j N0. generalize 0. induction u as [|x w IH]; intros i j N0; [destruct j; discriminate|]. destruct j; cbn in N0 |- *; [injection N0 as ->; left; rewrite Z.add_0_r; reflexivity|].
        right. replace (i + Z.pos (Pos.of_succ_nat j)) with (i + 1 + Z.of_nat j) by lia. exact (IH _ _ N0). }
      unfold Facts in Ls. rewrite Forall_forall in Ls. specialize (Ls _ I0). cbn in Ls. destruct Ls as (_ & _ & v & Lv & Pv). unfold is in Pv. subst v. rewrite <- Lv. f_equal. }
    clear HS HS1 Od Ld Os Ls Ap Fm Cp R. rename HS2 into HS. cbn [set_opttemp].
    seqs. rdi 1%nat. seqs. wrn D Rs 1%nat (is (Vptr bd (Ptrofs.repr (Ptrofs.unsigned dl + n)))).
    { intros v2 v Ev C. eapply plus_len in Ev; [|eassumption|eassumption|lia]. subst v2. destruct (cast_kept _ _ _ _ _ _ _ C) as [-> Lr]. exact Lr. }
    seqs. apply p_set. intros vq _. temps. seqs.
    eapply (s_store _ _ _ _ _ _ Rs) with (i := 0%nat); [eassumption|exact D|at_|cbn [nth_error]; reflexivity|eassumption|reflexivity|fits|]. redo.
    seqs. apply ret0; [cbn [call_cont]; exact Kk|]. split; [reflexivity|]. eapply st_weak; [exact HS|]. unfold Holds. cbn [app].
    replace (Ptrofs.unsigned dp + Z.of_nat (length (uo ++ u))) with (Ptrofs.unsigned dl + n) by (rewrite length_app; lia).
    apply Forall_cons; [eexists; split; [cbn [fst]; find|cbn [snd]; intros x Ix; cbn [In] in Ix |- *; tauto]|].
    apply Forall_cons; [eexists; split; [cbn [fst]; find|cbn [snd]; intros x Ix; cbn [In] in Ix |- *; tauto]|].
    apply Forall_cons; [eexists; split; [cbn [fst]; find|apply incl_refl]|].
    apply Forall_forall. intros x Ix. exists (snd x). split; [|apply incl_refl]. rewrite <- surjective_pairing. do 5 right. exact Ix.
  Qed.

  (** ** The front: is there room behind [last]? *)

  Definition s_move : statement := Eval cbv [snds fn_body F] in match snds 3 (fn_body F) with Ssequence s _ => s | s => s end.
  Definition s_big : statement := Eval cbv [s_move] in match s_move with Ssequence _ (Ssequence _ (Sifthenelse _ s _)) => s | s => s end.
  Ltac rdh H If := apply p_set; let v := fresh "v" in let Ev := fresh "Ev" in intros v Ev;
    eapply s_rd in Ev; [|eassumption|at_|exact I|exact H|eassumption|reflexivity|exact If]; subst v; know.

  Definition Temps (le : temp_env) (b : val) : Prop := le ! _r = Some r /\ le ! _b = Some b /\ le ! _buf = Some buf /\ le ! _n = Some (Vlong (Int64.repr n)).
  Lemma front_runs P ws hin hb hl he sl room Lr Lh Lu ih iu m K : is_call_cont K -> Dj (map fst ws) -> St ws m -> fits_in hin 80 ->
    nth_error ws 0 = Some (rg r 1344, Lr) -> In (96, Mint64, is hin) Lr ->
    nth_error ws ih = Some (rg hin 80, Lh) -> In (8, Mint64, is (Vptr hb hl)) Lh -> In (40, Mint64, is (Vptr hb he)) Lh ->
    nth_error ws iu = Some (rg buf 80, Lu) -> In (0, Mint64, is (Vptr bs sp)) Lu -> In (8, Mint64, is (Vptr bs sl)) Lu ->
    ih <> iu -> Ptrofs.unsigned sl = Ptrofs.unsigned sp + n -> Ptrofs.unsigned he = Ptrofs.unsigned hl + room -> 0 <= room <= Int64.max_signed ->
    (forall le, Temps le hin -> n <= room -> Post ge K P (State F s_tail K E le m)) ->
    (forall le, Temps le hin -> room < n -> Post ge K P (State F s_big (Kseq s_tail K) E le m)) ->
    Post ge K P (Callstate (Internal F) [r; buf] K m).
  Proof.
    intros CK D HS Fh Wr Ir Wh Ihl Ihe Wu Iup Iul Nu Hsl Hhe Hroom Small Big. ent F. rename m1 into m.
    assert (Hr : le ! _r = Some r) by (subst le; reflexivity). assert (Hbuf : le ! _buf = Some buf) by (subst le; reflexivity). ent2.
    change (fn_body F) with (Ssequence (Sset _b (Efield (Ederef (Etempvar _r (tptr treq)) treq) _header_in (tptr tbuf))) (snds 1 (fn_body F))).
    cbn [snds fn_body F]. fold s_tail. fold s_big.
    seqs. rdh Wr Ir. seqs. rdh Wu Iul. seqs. rdh Wu Iup. seqs. apply p_set. intros v Ev. eapply diff_val in Ev; [|eassumption|eassumption|exact Hsl|lia]. subst v. know.
    assert (Ne : buf <> hin).
    { intros Eq. pose proof (dj_nth _ D _ _ _ _ Nu Wh Wu) as Ap. cbn [fst] in Ap. rewrite Eq in Ap. destruct hin as [| | | | |b0 o0]; try contradiction. apply (Ap b0 (Ptrofs.unsigned o0)); cbn; lia. }
    seqs. apply p_if. intros vt bz Ev Bv. eapply eq_test in Ev; [|eassumption|eassumption|exact (fits_0 _ _ Fu ltac:(lia))|exact (fits_0 _ _ Fh ltac:(lia))|exact Bv]. destruct Ev as [_ Eb]. rewrite (Eb Ne). clear Eb Bv vt.
    apply p_set. intros v Ev. eapply eqz_val in Ev; [|eassumption|lia]. rewrite zeq_false in Ev by lia. subst v. know. seqs. ifc false.
    seqs. rdh Wh Ihe. seqs. rdh Wh Ihl. apply p_skip, p_if. intros vt bz1 Ev Bv. eapply room_val in Ev; [|eassumption|eassumption|eassumption|exact Hhe|lia|lia|exact Bv].
    subst bz1. clear Bv vt. destruct (zlt room n) as [L|L].
    - apply Big; [repeat split; assumption|exact L].
    - apply p_skip. apply Small; [repeat split; assumption|lia].
  Qed.

  (** [buf] is [r->header_in], or it is used up. *)
  Theorem nothing_runs hin sp' sl' m K : is_call_cont K -> St [(rg r 1344, [(96, Mint64, is hin)])] m -> own m (rg buf 80) ->
    Facts m (rg buf 80) [(0, Mint64, is (Vptr bs sp')); (8, Mint64, is (Vptr bs sl'))] -> fits_in hin 80 ->
    buf = hin \/ sp' = sl' -> Post ge K (fun v m' => v = Vlong Int64.zero /\ m' = m) (Callstate (Internal F) [r; buf] K m).
  Proof.
    clear Hn Hsp. intros CK HS Ou Lu Fh Eq. ent F. rename m1 into m.
    assert (Hr : le ! _r = Some r) by (subst le; reflexivity). assert (Hbuf : le ! _buf = Some buf) by (subst le; reflexivity). ent2.
    cbn [fn_body F]. seqs. rdi 0%nat.
    assert (HS2 : St [(rg buf 80, [(0, Mint64, is (Vptr bs sp')); (8, Mint64, is (Vptr bs sl'))])] m) by (split; [exact I|repeat constructor; [exact Ou|exact (Forall_inv Lu)|exact (Forall_inv (Forall_inv_tail Lu))]]).
    clear HS. rename HS2 into HS. seqs. rdi 0%nat. seqs. rdi 0%nat. seqs.
    destruct (Val.eq buf hin) as [Eb|Ne].
    - apply p_set. intros v _. temps. seqs. apply p_if. intros vt bz Ev Bv. eapply eq_test in Ev; [|eassumption|eassumption|exact (fits_0 _ _ Fu ltac:(lia))|exact (fits_0 _ _ Fh ltac:(lia))|exact Bv].
      rewrite (proj1 Ev Eb). calc (Vint Int.one). seqs. ifc true. apply ret0; [exact (is_call_same K CK)|auto].
    - destruct Eq as [Eq|Eq]; [contradiction|]. subst sl'. apply p_set. intros v Ev.
      eapply diff_val with (n := 0) in Ev; [|eassumption|eassumption|lia|split; vm_compute; discriminate]. subst v. know.
      seqs. apply p_if. intros vt bz Ev Bv. eapply eq_test in Ev; [|eassumption|eassumption|exact (fits_0 _ _ Fu ltac:(lia))|exact (fits_0 _ _ Fh ltac:(lia))|exact Bv].
      rewrite (proj2 Ev Ne). apply p_set. intros v Ev1. eapply eqz_val in Ev1; [|eassumption|split; vm_compute; discriminate]. cbn in Ev1. subst v. know. seqs. ifc true. apply ret0; [exact (is_call_same K CK)|auto].
  Qed.

  Theorem room_runs hin hb hp hl he sl room z X m K : let ws := (rg r 1344, [(96, Mint64, is hin)]) :: (rg hin 80, [(0, Mint64, is (Vptr hb hp)); (8, Mint64, is (Vptr hb hl)); (40, Mint64, is (Vptr hb he))]) ::
      (rg buf 80, [(0, Mint64, is (Vptr bs sp)); (8, Mint64, is (Vptr bs sl))]) :: (rg (Vptr hb hp) (Z.of_nat (length z) + room), bytes_from 0 z) :: c_src :: X in
    is_call_cont K -> Dj (map fst ws) -> St ws m -> fits_in hin 80 -> fits_in (Vptr hb hp) (Z.of_nat (length z) + room) ->
    Ptrofs.unsigned hl = Ptrofs.unsigned hp + Z.of_nat (length z) -> Ptrofs.unsigned he = Ptrofs.unsigned hl + room -> Ptrofs.unsigned sl = Ptrofs.unsigned sp + n -> n <= room <= Int64.max_signed ->
    Post ge K (fun v m' => v = Vlong Int64.zero /\ St (Holds hin hb hp (Z.of_nat (length z) + room) (z ++ u) ++ X) m') (Callstate (Internal F) [r; buf] K m).
  Proof.
    intros ws CK D HS Fh Fd Hl He Hs Hro. subst ws. eapply front_runs with (ih := 1%nat) (iu := 2%nat) (hb := hb) (hl := hl) (he := he) (sl := sl) (room := room); try exact D; try exact HS; try reflexivity; try eassumption; try lia; [find|find|find|find|find|].
    intros le (Hr & Hb & Hbu & Hnn) _. eapply tail_runs; try eassumption; [exact (is_call_same K CK)|lia|lia|]. weak HS.
  Qed.

  (** ** Another buffer (IV248) *)

  Definition s_get : statement := Eval cbv [snds s_big] in match snds 1 s_big with Ssequence s _ => s | s => s end.
  Definition s_push : statement := Eval cbv [snds s_big] in snds 2 s_big.

  (** The new buffer holds [u] and is the buffer of [cl], the first link of
      [hc->busy]; or NGX_ERROR. *)
  Definition Moved (b : val) (bf : block) (fp : ptrofs) (cap : Z) (hc cl : val) (X : list cell) (v : val) (m' : mem) : Prop :=
    v = Vlong (Int64.repr (-1)) \/
    (v = Vlong Int64.zero /\ n <= cap /\ St (Holds b bf fp cap u ++ (rg hc 56, [(16, Mint64, is cl)]) :: (rg cl 16, [(0, Mint64, is b)]) :: X) m').

  Lemma push_runs b bf fp fe cap hc cl X le m K : let ws := (rg r 1344, []) :: (rg b 80, [(0, Mint64, is (Vptr bf fp)); (8, Mint64, is (Vptr bf fp)); (40, Mint64, is (Vptr bf fe))]) ::
      (rg buf 80, [(0, Mint64, is (Vptr bs sp))]) :: (rg (Vptr bf fp) cap, []) :: c_src :: (rg hc 56, []) :: (rg cl 16, [(0, Mint64, is b)]) :: X in
    is_call_cont K -> Dj (map fst ws) -> St ws m -> fits_in b 80 -> fits_in (Vptr bf fp) cap -> fits_in hc 56 -> fits_in cl 16 -> 
    Ptrofs.unsigned fe = Ptrofs.unsigned fp + cap -> 0 <= cap <= Int64.max_signed -> Temps le b -> le ! _hc = Some hc -> le ! _cl = Some cl ->
    Post ge K (Moved b bf fp cap hc cl X) (State F s_push (Kseq s_tail K) E le m).
  Proof.
    intros ws CK D HS Fb Fd Fh Fc He Hc (Hr & Hb & Hbu & Hnn) Hhc Hcl. subst ws. pose proof (Rt ge create palloc pcalloc A) as Rs. pose proof D as D0. cbn [map fst] in D. unfold s_push.
    seqs. apply p_set. intros v0 _. temps. seqs. wr D Rs 6%nat.
    seqs. wrn D Rs 5%nat (is cl). { intros ? ? Ev C. eapply st_temp; eassumption. }
    seqs. apply p_set. intros v1 _. temps. seqs. wr D Rs 5%nat.
    seqs. wrn D Rs 0%nat (is b). { intros ? ? Ev C. eapply st_temp; eassumption. }
    seqs. rdi 1%nat. seqs. rdi 1%nat. apply p_skip, p_if. intros vt bz Ev Bv.
    eapply room_val in Ev; [|eassumption|eassumption|eassumption|exact He|lia|lia|exact Bv]. subst bz. clear Bv vt. destruct (zlt cap n) as [L|L].
    - (* too large *)
      assert (End : forall le m, Post ge K (Moved b bf fp cap hc cl X) (State F (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))) (Kseq s_tail K) E le m)).
      { intros ? ?. apply ret1; [cbn [call_cont]; exact (is_call_same K CK)|left; reflexivity]. }
      seqs. apply p_set. intros v2 _. temps. seqs. apply p_set. intros v3 _. temps. seqs. apply p_set. intros v4 _. temps. seqs. apply p_if. intros _ bz _ _. destruct bz; [|apply p_skip, End].
      seqs. apply p_set. intros v5 _. temps. seqs. apply p_set. intros v6 _. temps. seqs. apply p_call with (1 := eq_refl). intros vf args fd _ _ _. apply p_use; [cbn [ksize]; lia|]. intros v7 m7 _. apply p_skip, End.
    - apply p_skip. fold s_tail.
      eapply post_imp; [|eapply (tail_runs b bf fp fp cap [] ((rg hc 56, [(16, Mint64, is cl)]) :: (rg cl 16, [(0, Mint64, is b)]) :: X)); try eassumption; [exact (is_call_same K CK)|lia|cbn [length]; lia|cbn [length]; lia|weak HS]].
      intros v mv [Ev Q]. right. split; [exact Ev|]. split; [lia|exact Q].
  Qed.

  Theorem free_runs hin hb hl he sl room b bf fp fe cap hc cl X m K :
    let ws := (rg r 1344, [(96, Mint64, is hin); (1096, Mint64, is hc)]) :: (rg b 80, [(0, Mint64, is (Vptr bf fp)); (8, Mint64, is (Vptr bf fp)); (40, Mint64, is (Vptr bf fe))]) ::
      (rg buf 80, [(0, Mint64, is (Vptr bs sp)); (8, Mint64, is (Vptr bs sl))]) :: (rg (Vptr bf fp) cap, []) :: c_src :: (rg hc 56, [(32, Mint64, is cl)]) :: (rg cl 16, [(0, Mint64, is b)]) ::
      (rg hin 80, [(8, Mint64, is (Vptr hb hl)); (40, Mint64, is (Vptr hb he))]) :: X in
    is_call_cont K -> Dj (map fst ws) -> St ws m -> fits_in hin 80 -> fits_in b 80 -> fits_in (Vptr bf fp) cap -> fits_in hc 56 -> fits_in cl 16 ->
    Ptrofs.unsigned he = Ptrofs.unsigned hl + room -> Ptrofs.unsigned sl = Ptrofs.unsigned sp + n -> 0 <= room < n -> Ptrofs.unsigned fe = Ptrofs.unsigned fp + cap -> 0 <= cap <= Int64.max_signed ->
    Post ge K (Moved b bf fp cap hc cl ((rg hin 80, []) :: X)) (Callstate (Internal F) [r; buf] K m).
  Proof.
    intros ws CK D HS Fh Fb Fd Fhc Fc He Hs Hro Hfe Hcap. subst ws. pose proof (Rt ge create palloc pcalloc A) as Rs.
    eapply front_runs with (ih := 7%nat) (iu := 2%nat) (hb := hb) (hl := hl) (he := he) (sl := sl) (room := room); try exact D; try exact HS; try reflexivity; try eassumption; try lia; [find|find|find|find|find|].
    intros le (Hr & Hb & Hbu & Hnn) _. pose proof D as D0. cbn [map fst] in D. unfold s_big.
    seqs. rdi 0%nat. seqs. rdi 5%nat. seqs. apply p_if. intros vt bz Ev Bv. eapply temp_val in Ev; [|eassumption]. subst vt. rewrite (proj2 (ptr_true _ _ _ _ Bv) (fits_0 _ _ Fc ltac:(lia))). clear Bv.
    seqs. rdi 5%nat. seqs. apply p_set. intros v0 _. temps. seqs. wr D Rs 5%nat. seqs. rdi 6%nat. apply p_skip. fold s_push.
    eapply push_runs; try eassumption; [|repeat split; assumption]. weak HS.
  Qed.

  (** *** A buffer from the connection's pool *)

  Lemma pool_store pl : forall m y ch b z v m', pool m pl -> own m y -> (forall i, z <= i < z + size_chunk ch -> inr y b i) -> Mem.store ch m b z v = Some m' -> pool m' pl.
  Proof. intros m y ch b z v m' R. exact (al_pool_store _ _ _ _ A _ _ _ _ _ _ _ _ R). Qed.

  Lemma size_args le m x t s ty (z : Z) al p : eval_exprlist ge E le m (Etempvar x (tptr t) :: Esizeof ty tulong :: nil) (tptr s :: tulong :: nil) al -> le ! x = Some p ->
    sizeof cenv ty = z -> al = [p; Vlong (Int64.repr z)].
  Proof.
    intros H X Sz. destruct (args2 _ _ _ _ _ _ _ _ _ H X eq_refl) as (n1 & -> & En).
    - intros v Ev. apply no_lv in Ev; [|intros ? ? ? Q; inv Q]. subst v. unfold Vptrofs. change Archi.ptr64 with true. eauto.
    - apply no_lv in En; [|intros ? ? ? Q; inv Q]. rewrite (un_cenv _ _ _ _ _ U) in En. change (prog_comp_env prog) with cenv in En. rewrite Sz in En. rewrite En. do 2 f_equal.
      unfold Vptrofs. change Archi.ptr64 with true. cbv iota. f_equal. unfold Ptrofs.to_int64. change Int64.repr with Int64.repr. rewrite <- (Int64.repr_unsigned (Int64.repr (Ptrofs.unsigned _))). rewrite Ptrofs.unsigned_repr_eq.
      apply Int64.eqm_samerepr. change Ptrofs.modulus with Int64.modulus. eapply Int64.eqm_trans; [apply Int64.eqm_sym, Int64.eqm_unsigned_repr|]. apply Int64.eqm_sym, Zbits.eqmod_mod. reflexivity.
  Qed.

  Lemma temp_runs ws pl sz m K : is_call_cont K -> Dj (map fst ws) -> Sta (fun m => pool m pl) ws m -> 0 <= sz <= Int64.max_signed ->
    Post ge K (fun v m' => v = Vnullptr \/ exists bf fp, fits_in v 80 /\ fits_in (Vptr bf fp) sz /\
      let ws' := (rg (Vptr bf fp) sz, []) :: (rg v 80, [(0, Mint64, is (Vptr bf fp)); (8, Mint64, is (Vptr bf fp)); (40, Mint64, is (Vptr bf (Ptrofs.repr (Ptrofs.unsigned fp + sz))))]) :: ws in
      Sta (fun m => pool m pl) ws' m' /\ Dj (map fst ws')) (Callstate (Internal f_ngx_create_temp_buf) [pl; Vlong (Int64.repr sz)] K m).
  Proof.
    intros CK D HS Hsz. pose proof (pool_store pl) as Rs. ent f_ngx_create_temp_buf. rename m1 into m.
    assert (Hp : le ! _pool = Some pl) by (subst le; reflexivity). assert (Hz : le ! _size = Some (Vlong (Int64.repr sz))) by (subst le; reflexivity). ent2.
    cbn [fn_body f_ngx_create_temp_buf]. set (G := f_ngx_create_temp_buf). pose proof (is_call_same K CK) as Kk.
    assert (Null : forall le m k, call_cont k = K -> Post ge K (fun v m' => v = Vnullptr \/ exists bf fp, fits_in v 80 /\ fits_in (Vptr bf fp) sz /\
      let ws' := (rg (Vptr bf fp) sz, []) :: (rg v 80, [(0, Mint64, is (Vptr bf fp)); (8, Mint64, is (Vptr bf fp)); (40, Mint64, is (Vptr bf (Ptrofs.repr (Ptrofs.unsigned fp + sz))))]) :: ws in
      Sta (fun m => pool m pl) ws' m' /\ Dj (map fst ws')) (State G (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))) k E le m)).
    { intros ? ? k Kk2. apply p_return. intros v2 v Ev C. apply null_val in Ev. subst v2. vm_compute in C. injection C as <-. rewrite Kk2. apply p_ret. left. reflexivity. }
    seqs. callee (un_pcalloc _ _ _ _ _ U).
    eapply (size_args _ _ _ _ _ _ 80) in Ea; [|eassumption|vm_compute; reflexivity]. subst args. apply p_use; [cbn [ksize]; lia|]. intros v1 m1 R. apply (call_fd _ _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
    destruct (al_pcalloc _ _ _ _ A _ _ _ _ _ (proj1 HS) R) as (Kp & Pp & Al). cbn [set_opttemp]. know. seqs. apply p_set. intros v2 Ev. eapply temp_val in Ev; [|eassumption]. subst v2. know.
    seqs. apply p_if. intros vt bz Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. destruct Ev as [Tn Tp]. destruct bz; [apply Null; exact Kk|].
    destruct Al as [->|(bn & on & -> & _ & Ft & On & An & _)]; [discriminate (Tn eq_refl)|]. clear Tn Tp Bv vt.
    change (Int64.unsigned (Int64.repr 80)) with 80 in *. assert (Fb : fits_in (Vptr bn on) 80) by exact Ft. change (bn, Ptrofs.unsigned on, 80) with (rg (Vptr bn on) 80) in *.
    destruct (st_grow _ _ _ _ _ _ _ _ _ _ HS D Kp Pp On An) as [HS1 D1]. clear HS Kp Pp On An R. rename HS1 into HS.
    (* ngx_palloc(pool, size) *)
    seqs. callee (un_palloc _ _ _ _ _ U).
    assert (args = [pl; Vlong (Int64.repr sz)]) as ->.
    { repeat match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
      repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => eapply temp_val in H; [|eassumption]; subst end.
      repeat match goal with H : sem_cast _ (typeof (Etempvar _ (tptr _))) _ _ = Some _ |- _ => apply cast_ptr in H; subst end.
      match goal with H : sem_cast _ (typeof (Etempvar _ tulong)) _ _ = Some _ |- _ => apply cast_long in H; subst end. reflexivity. }
    apply p_use; [cbn [ksize]; lia|]. intros v3 m3 R. apply (call_fd _ _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
    destruct (al_palloc _ _ _ _ A _ _ _ _ _ (proj1 HS) R) as (Kp & Pp & Al). cbn [set_opttemp]. know.
    assert (Uz : Int64.unsigned (Int64.repr sz) = sz) by (apply Int64.unsigned_repr; change Int64.max_unsigned with 18446744073709551615; change Int64.max_signed with 9223372036854775807 in Hsz; lia). rewrite Uz in Al.
    destruct Al as [->|(bf & fp & -> & Ff & Of & Af)].
    - assert (HS1 : Sta (fun m => pool m pl) [(rg (Vptr bn on) 80, [])] m3).
      { split; [exact Pp|]. constructor; [|constructor]. split; [exact (proj1 (Kp _ (proj1 (st_nth _ _ _ _ _ _ _ _ 0 _ _ HS eq_refl))))|constructor]. }
      assert (D2 : Dj (map fst [(rg (Vptr bn on) 80, @nil fact)])) by (repeat constructor).
      clear HS. rename HS1 into HS. seqs. wrn D2 Rs 0%nat (is Vnullptr). { intros ? ? Ev C. eapply st_temp; eassumption. }
      seqs. rdi 0%nat. seqs. apply p_if. intros vt bz Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. rewrite (proj1 Ev eq_refl). apply Null. exact Kk.
    - change (bf, Ptrofs.unsigned fp, sz) with (rg (Vptr bf fp) sz) in *. assert (Fd : fits_in (Vptr bf fp) sz) by exact Ff.
      destruct (st_grow _ _ _ _ _ _ _ _ _ _ HS D1 Kp Pp Of Af) as [HS1 D2]. clear HS D1 Kp Pp Of Af R. rename HS1 into HS. pose proof D2 as D3. cbn [map fst] in D2, D3.
      seqs. wrn D2 Rs 1%nat (is (Vptr bf fp)). { intros ? ? Ev C. eapply st_temp; eassumption. }
      seqs. rdi 1%nat. seqs. apply p_if. intros vt bz Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. rewrite (proj2 Ev _ _ eq_refl). clear Ev Bv vt.
      seqs. rdi 1%nat. seqs. wrn D2 Rs 1%nat (is (Vptr bf fp)). { intros ? ? Ev C. eapply st_temp; eassumption. }
      seqs. rdi 1%nat. seqs. wrn D2 Rs 1%nat (is (Vptr bf fp)). { intros ? ? Ev C. eapply st_temp; eassumption. }
      seqs. rdi 1%nat. seqs. wrn D2 Rs 1%nat (is (Vptr bf (Ptrofs.repr (Ptrofs.unsigned fp + sz)))).
      { intros v2 v Ev C. eapply plus_len in Ev; [|eassumption|eassumption|lia]. subst v2. destruct (cast_kept _ _ _ _ _ _ _ C) as [-> Lr]. exact Lr. }
      seqs. wrb D2 Rs 1%nat. seqs. apply p_return. intros v2 v Ev C. eapply temp_val in Ev; [|eassumption]. subst v2. apply cast_ptr in C. subst v. cbn [call_cont]. rewrite Kk. apply p_ret.
      right. exists bf, fp. split; [exact Fb|]. split; [exact Fd|]. split; [weak HS|exact D3].
  Qed.

  Lemma at_shift le m a b o d bf : At ge le m a (Vptr b o) d bf -> At ge le m a (Vptr b (Ptrofs.add o (Ptrofs.repr d))) 0 bf.
  Proof. intros H b' o' bf' L. destruct (H _ _ _ L) as (b1 & o1 & Eq & -> & -> & ->). injection Eq as <- <-. eexists _, _. split; [reflexivity|]. rewrite Ptrofs.add_zero. auto. Qed.

  (** [ngx_alloc_chain_link] of a pool that keeps no free link. *)
  Lemma link_runs ws bp op i m K : is_call_cont K -> Dj (map fst ws) -> Sta (fun m => pool m (Vptr bp op)) ws m -> fits_in (Vptr bp op) 80 ->
    nth_error ws i = Some (rg (Vptr bp (Ptrofs.add op (Ptrofs.repr 48))) 8, [(0, Mint64, is Vnullptr)]) ->
    Post ge K (fun v m' => v = Vnullptr \/ (fits_in v 16 /\ let ws' := (rg v 16, []) :: ws in Sta (fun m => pool m (Vptr bp op)) ws' m' /\ Dj (map fst ws')))
      (Callstate (Internal f_ngx_alloc_chain_link) [Vptr bp op] K m).
  Proof.
    intros CK D HS Fp Wi. ent f_ngx_alloc_chain_link. rename m1 into m. assert (Hp : le ! _pool = Some (Vptr bp op)) by (subst le; reflexivity). ent2.
    cbn [fn_body f_ngx_alloc_chain_link]. set (G := f_ngx_alloc_chain_link). pose proof (is_call_same K CK) as Kk.
    assert (Fp' : fits_in (Vptr bp (Ptrofs.add op (Ptrofs.repr 48))) 8) by (cbn [fits_in] in *; rewrite (ofs_add _ _ 80) by lia; lia).
    seqs. apply p_set. intros v Ev. eapply s_rd in Ev; [|exact HS|apply at_shift; at_|exact I|exact Wi|exact Fp'|reflexivity|left; reflexivity]. subst v. know.
    seqs. apply p_if. intros vt bz0 Ev Bv. eapply temp_val in Ev; [|eassumption]. subst vt. rewrite (proj1 (ptr_true _ _ _ _ Bv) eq_refl). clear Bv.
    seqs. callee (un_palloc _ _ _ _ _ U). eapply (size_args _ _ _ _ _ _ 16) in Ea; [|eassumption|vm_compute; reflexivity]. subst args.
    apply p_use; [cbn [ksize]; lia|]. intros v1 m1 R. apply (call_fd _ _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
    destruct (al_palloc _ _ _ _ A _ _ _ _ _ (proj1 HS) R) as (Kp & Pp & Al). cbn [set_opttemp]. know. seqs. apply p_set. intros v2 Ev. eapply temp_val in Ev; [|eassumption]. subst v2. know.
    seqs. apply p_if. intros vt bz Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. destruct Ev as [Tn Tp].
    destruct Al as [->|(bn & on & -> & Ft & On & An)].
    - rewrite (Tn eq_refl). apply p_return. intros v2 v Ev C. apply null_val in Ev. subst v2. vm_compute in C. injection C as <-. cbn [call_cont]. rewrite Kk. apply p_ret. left. reflexivity.
    - rewrite (Tp _ _ eq_refl). change (Int64.unsigned (Int64.repr 16)) with 16 in *. change (bn, Ptrofs.unsigned on, 16) with (rg (Vptr bn on) 16) in *.
      seqs. apply p_return. intros v2 v Ev C. eapply temp_val in Ev; [|eassumption]. subst v2. apply cast_ptr in C. subst v. cbn [call_cont]. rewrite Kk. apply p_ret.
      right. split; [exact Ft|]. exact (st_grow _ _ _ _ _ _ _ _ _ _ HS D Kp Pp On An).
  Qed.

  (** An element of an array of pointers. *)
  Lemma at_elem le m x z b o ix : le ! x = Some (Vptr b o) -> le ! z = Some (Vlong ix) ->
    At ge le m (Ederef (Ebinop Oadd (Etempvar x (tptr (tptr tvoid))) (Etempvar z tulong) (tptr (tptr tvoid))) (tptr tvoid)) (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_int64 ix)))) 0 Full.
  Proof.
    intros X Z b' o' bf' L. eexists _, _. split; [reflexivity|]. rewrite Ptrofs.add_zero. inv L.
    match goal with H : eval_expr _ _ _ _ _ _ |- _ => inv H; [|match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end] end.
    repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [tval H X|tval H Z] end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => injection H as <- <- end. auto.
  Qed.

  Ltac permc := cbn [app]; match goal with
    | |- Permutation ?l ?l => apply Permutation_refl
    | |- Permutation (?a :: ?l) ?l2 => let rec go pre post := match post with
        | a :: ?q => change l2 with (pre ++ a :: q); apply Permutation_cons_app
        | ?x :: ?q => let p := eval cbn [app] in (pre ++ [x]) in go p q end in go (@nil region) l2; permc end.

  (** What a new buffer needs: [r->srv_conf[ngx_http_core_module.ctx_index]]
      is [cf], and [cf->large_client_header_buffers.size] is [sz]; the pool
      of [c] keeps no free link. *)
  Definition conf_cells (c : val) (bp : block) (op : ptrofs) (bv : block) (ov : ptrofs) (bq : block) (ix : int64) (cf : val) (sz : Z) : list cell :=
    [(rg c 224, [(88, Mint64, is (Vptr bp op))]); (rg (Vptr bv (Ptrofs.add ov (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_int64 ix)))) 8, [(0, Mint64, is cf)]);
     (rg (Vptr bq Ptrofs.zero) 200, [(0, Mint64, is (Vlong ix))]); (rg cf 184, [(112, Mint64, is (Vlong (Int64.repr sz)))]); (rg (Vptr bp (Ptrofs.add op (Ptrofs.repr 48))) 8, [(0, Mint64, is Vnullptr)])].
  Theorem new_runs hin hb hl he sl room hc c bp op bv ov bq ix cf sz X m K :
    let ws := (rg r 1344, [(96, Mint64, is hin); (1096, Mint64, is hc); (32, Mint64, is (Vptr bv ov)); (8, Mint64, is c)]) :: (rg buf 80, [(0, Mint64, is (Vptr bs sp)); (8, Mint64, is (Vptr bs sl))]) ::
      c_src :: (rg hc 56, [(32, Mint64, is Vnullptr)]) :: (rg hin 80, [(8, Mint64, is (Vptr hb hl)); (40, Mint64, is (Vptr hb he))]) :: conf_cells c bp op bv ov bq ix cf sz ++ X in
    is_call_cont K -> Dj (map fst ws) -> Sta (fun m => pool m (Vptr bp op)) ws m -> fits_in hin 80 -> fits_in hc 56 -> fits_in c 224 -> fits_in cf 184 -> fits_in (Vptr bp op) 80 ->
    fits_in (Vptr bv (Ptrofs.add ov (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_int64 ix)))) 8 -> Genv.find_symbol ge _ngx_http_core_module = Some bq ->
    Ptrofs.unsigned he = Ptrofs.unsigned hl + room -> Ptrofs.unsigned sl = Ptrofs.unsigned sp + n -> 0 <= room < n -> 0 <= sz <= Int64.max_signed ->
    Post ge K (fun v m' => exists b bf fp cl, (v = Vlong Int64.zero -> fits_in b 80 /\ fits_in (Vptr bf fp) sz) /\ Moved b bf fp sz hc cl [] v m') (Callstate (Internal F) [r; buf] K m).
  Proof.
    intros ws CK D HS Fh Fhc Fc Fcf Fp Fsl Fq He Hs Hro Hsz. subst ws. unfold conf_cells in *. cbn [app] in HS, D. pose proof (pool_store (Vptr bp op)) as Rs.
    eapply front_runs with (ih := 4%nat) (iu := 1%nat) (hb := hb) (hl := hl) (he := he) (sl := sl) (room := room); try exact D; try exact (st_true _ _ _ _ _ _ _ _ HS); try reflexivity; try eassumption; try lia; [find|find|find|find|find|].
    intros le (Hr & Hb & Hbu & Hnn) _. pose proof D as D0. unfold s_big. assert (Fmq : fits_in (Vptr bq Ptrofs.zero) 200) by (vm_compute; discriminate).
    pose proof (is_call_same K CK) as Kk.
    assert (Err : forall le m k, call_cont k = K -> Post ge K (fun v m' => exists b bf fp cl, (v = Vlong Int64.zero -> fits_in b 80 /\ fits_in (Vptr bf fp) sz) /\ Moved b bf fp sz hc cl [] v m')
      (State F (Sreturn (Some (Eunop Oneg (Econst_int (Int.repr 1) tint) tint))) k E le m)).
    { intros ? ? k Kk2. apply ret1; [exact Kk2|]. exists Vundef, bs, sp, Vundef. split; [discriminate|left; reflexivity]. }
    seqs. rdi 0%nat. seqs. rdi 3%nat. seqs. apply p_if. intros vt bz0 Ev Bv. eapply temp_val in Ev; [|eassumption]. subst vt. rewrite (proj1 (ptr_true _ _ _ _ Bv) eq_refl). clear Bv.
    seqs. rdi 0%nat. seqs. apply p_set. intros v Ev. eapply (s_rd _ _ _ _ _ _ 7) in Ev; [|exact HS|eapply at_glob; [walk_cenv; vm_compute; reflexivity|exact Fq]|exact I|cbn [nth_error]; reflexivity|exact Fmq|reflexivity|find]. subst v. know.
    seqs. apply p_set. intros v Ev. eapply (s_rd _ _ _ _ _ _ 6) in Ev; [|exact HS|eapply at_elem; eassumption|exact I|cbn [nth_error]; reflexivity|exact Fsl|reflexivity|find]. subst v. know.
    (* ngx_create_temp_buf(r->connection->pool, cscf->large_client_header_buffers.size) *)
    seqs. rdi 0%nat. seqs. rdi 5%nat. seqs. rdi 8%nat. seqs. callee (cf_temp _ _ _ Cf).
    assert (args = [Vptr bp op; Vlong (Int64.repr sz)]) as ->.
    { repeat match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
      repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => eapply temp_val in H; [|eassumption]; subst end.
      repeat match goal with H : sem_cast _ (typeof (Etempvar _ (tptr _))) _ _ = Some _ |- _ => apply cast_ptr in H; subst end.
      match goal with H : sem_cast _ (typeof (Etempvar _ tulong)) _ _ = Some _ |- _ => apply cast_long in H; subst end. reflexivity. }
    clear Ea. apply p_use; [cbn [ksize]; lia|]. intros v1 m1 R. eapply temp_runs in R; [|exact I|exact D0|exact HS|exact Hsz].
    cbn [set_opttemp]. know. seqs. apply p_set. intros v2 Ev. eapply temp_val in Ev; [|eassumption]. subst v2. know.
    seqs. apply p_if. intros vt bz Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. destruct Ev as [Tn Tp]. destruct bz; [apply Err; exact Kk|].
    destruct R as [->|(bf & fp & Fb & Fd & HS1 & D1)]; [discriminate (Tn eq_refl)|]. clear Tn Tp Bv vt HS D. rename HS1 into HS.
    (* ngx_alloc_chain_link(r->connection->pool) *)
    seqs. rdi 2%nat. seqs. rdi 7%nat. seqs. callee (cf_chain _ _ _ Cf). eapply args1 in Ea; [|eassumption]. subst args.
    apply p_use; [cbn [ksize]; lia|]. intros v3 m3 R. eapply (link_runs _ _ _ 11) in R; [|exact I|exact D1|exact HS|exact Fp|reflexivity].
    cbn [set_opttemp]. know. seqs. apply p_set. intros v2 Ev. eapply temp_val in Ev; [|eassumption]. subst v2. know.
    seqs. apply p_if. intros vt bz1 Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. destruct Ev as [Tn Tp]. destruct bz1; [apply Err; exact Kk|].
    destruct R as [->|(Fl & HS1 & D2)]; [discriminate (Tn eq_refl)|]. clear Tn Tp Bv vt HS D1. rename HS1 into HS.
    seqs. wrn D2 Rs 0%nat (is v1). { intros ? ? Ev C. eapply st_temp; eassumption. }
    apply p_skip. fold s_push. eapply post_imp; [intros v mv Q; exists v1, bf, fp, v3; split; [intros _; split; assumption|exact Q]|].
    eapply (push_runs v1 bf fp (Ptrofs.repr (Ptrofs.unsigned fp + sz)) sz hc v3 []); try eassumption.
    - eapply (dj_app_l _ (map fst ((rg hin 80, @nil fact) :: conf_cells c bp op bv ov bq ix cf sz ++ X))). eapply dj_perm; [|exact D2]. unfold conf_cells. cbn [map fst app]. permc.
    - apply st_true in HS. weak HS.
    - cbn [fits_in] in Fd. pose proof (Ptrofs.unsigned_range fp). apply Ptrofs.unsigned_repr. lia.
    - repeat split; assumption.
  Qed.
End Copy.
