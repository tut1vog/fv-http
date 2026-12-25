(** * [ngx_http_set_keepalive]: from one request to the next (IV231-IV238)

    The function that ends a request on a kept connection.  If bytes are left
    in the request's buffer, it frees the request, creates the next one on
    the same buffer and posts the read event with
    [ngx_http_process_request_line] as handler.  Here that part is followed
    statement by statement, for every call with [b->pos < b->last]:

    - [Callees]: the functions outside the unit, each known by the places
      where it writes ([Cells.Frame]); none of them is said to leave a value;
    - [Names], [ws0]: the structs at the call, as regions with the few facts
      that are used;
    - [rest_runs]: from [r->keepalive = 0] to the return, for any buffer that
      [ngx_http_alloc_request] will find again ([Source]);
    - [pick_own]: that buffer is [c->buffer] and [hc->busy] is NULL;
    - [pick_large]: it is the buffer of a link of [hc->busy].  The loop moves
      the other buffers to [hc->free] and frees the link; the next
      [ngx_alloc_chain_link] hands that very link out again, so this path
      has no failure of an allocation;
    - [Closed], [Handed]: the two ends.

    [Handoff] states the result by what C expressions read. *)

From Stdlib Require Import List Permutation ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract RunTo ReqMem InitRun CreateRun Cells.
Import ListNotations.
Local Open Scope Z_scope.

Notation tev := (Tstruct _ngx_event_s noattr).
Notation tbuf := (Tstruct _ngx_buf_s noattr).
Notation tque := (Tstruct _ngx_queue_s noattr).

Definition nowhere : region := (1%positive, 0, 0).

(** ** The functions it calls *)

Definition fn_at (ge : genv) (i : ident) (fd : fundef) : Prop := exists b, Genv.find_symbol ge i = Some b /\ Genv.find_funct_ptr ge b = Some fd.

(** The callees outside the unit are known by where they write. *)
Record Callees (ge : genv) (rdy : mem -> Prop) (own : mem -> region -> Prop) (freq rdev dtimer close : fundef) : Prop := mkCallees {
  ce_create : fn_at ge _ngx_http_create_request (Internal f_ngx_http_create_request);
  ce_chain : fn_at ge _ngx_alloc_chain_link (Internal f_ngx_alloc_chain_link);
  ce_free : fn_at ge _ngx_http_free_request freq;
  ce_rdev : fn_at ge _ngx_handle_read_event rdev;
  ce_timer : fn_at ge _ngx_event_del_timer dtimer;
  ce_prl : exists b, Genv.find_symbol ge _ngx_http_process_request_line = Some b;
  ce_close : fn_at ge _ngx_http_close_connection close;
  (** [ngx_http_free_request(r, 0)] gives up [r] and its pool; it writes the
      log's [action], the log context and the last flags of [c]. *)
  ce_free_ok m r c lg cx v m' : rdy m -> own m (rg r 1344) -> own m (rg c 224) -> own m (rg lg 80) -> own m (rg cx 24) ->
    Facts m (rg r 1344) [(8, Mint64, is c)] -> Facts m (rg c 224) [(80, Mint64, is lg)] -> Facts m (rg lg 80) [(40, Mint64, is cx)] ->
    returns ge freq [r; Vlong Int64.zero] m v m' -> rdy m' /\ Frame own (rg r 1344) [rgo lg 64 8; rgo cx 0 24; rgo c 216 4] m m';
  (** [ngx_handle_read_event(rev, 0)] writes [rev], but not [rev->data]. *)
  ce_rdev_ok m rev v m' : rdy m -> own m (rg rev 104) -> returns ge rdev [rev; Vlong Int64.zero] m v m' -> rdy m' /\ Frame own nowhere [rgo rev 8 96] m m';
  (** [ngx_event_del_timer(rev)] writes [rev], not [rev->data], and may
      relink the timer of [c]'s other event. *)
  ce_timer_ok m c rev wev v m' : own m (rg c 224) -> own m (rg rev 104) -> Facts m (rg c 224) [(8, Mint64, is rev); (16, Mint64, is wev)] ->
    returns ge dtimer [rev] m v m' -> Frame own nowhere [rgo rev 8 96; rgo wev 0 88] m m' }.

(** ** The state at the call *)

(** The bytes [w] at a pointer. *)
Fixpoint bytes_from (i : Z) (w : list int) : list fact :=
  match w with
  | [] => []
  | x :: w => (i, Mint8unsigned, is (Vint x)) :: bytes_from (i + 1) w
  end.

(** [n_bx]: facts of [r->header_in] that the function neither uses nor
    changes. *)
Record Names := mkNames { n_r : val; n_c : val; n_lg : val; n_cx : val; n_b : val; n_cb : val; n_hc : val; n_rev : val; n_wev : val; n_qp : val; n_pl : val; n_bq : block; n_bx : list fact }.

Section Cellsof.
  Variable n : Names.
  Variables (bb : block) (os op ol : ptrofs) (w : list int).
  Definition c_facts : list fact := [(8, Mint64, is (n_rev n)); (16, Mint64, is (n_wev n)); (168, Mint64, is (n_cb n)); (88, Mint64, is (n_pl n))].
  Definition c_head : list cell := [(rg (n_c n) 224, (80, Mint64, is (n_lg n)) :: c_facts); (rg (n_lg n) 80, [(40, Mint64, is (n_cx n))]); (rg (n_cx n) 24, [])].
  Definition c_old : cell := (rg (n_r n) 1344, [(8, Mint64, is (n_c n)); (1096, Mint64, is (n_hc n)); (96, Mint64, is (n_b n))]).
  Definition c_buf : list cell := [(rg (n_b n) 80, (0, Mint64, is (Vptr bb op)) :: (8, Mint64, is (Vptr bb ol)) :: n_bx n); (rg (Vptr bb os) (Z.of_nat (length w)), bytes_from 0 w)].
  Definition c_rest (busy : val) (ex : list cell) : list cell :=
    (rg (n_hc n) 56, [(16, Mint64, is busy)]) :: (rg (n_rev n) 104, [(0, Mint64, is (n_c n))]) :: (rg (n_wev n) 88, []) ::
    (rg (Vptr (n_bq n) Ptrofs.zero) 16, [(0, Mint64, is (n_qp n))]) :: ex.
  Record Fits : Prop := mkFits {
    ft_r : fits_in (n_r n) 1344; ft_c : fits_in (n_c n) 224; ft_lg : fits_in (n_lg n) 80; ft_cx : fits_in (n_cx n) 24; ft_b : fits_in (n_b n) 80;
    ft_hc : fits_in (n_hc n) 56; ft_rev : fits_in (n_rev n) 104; ft_wev : fits_in (n_wev n) 88; ft_pl : fits_in (n_pl n) 80 }.
End Cellsof.

Section Keep.
  Context {TR : Run}.
  Variable ge : genv.
  Variables create palloc pcalloc destroy : fundef.
  Hypothesis U : Unit ge create palloc pcalloc destroy.
  Variable A : Alloc ge create palloc pcalloc.
  Local Notation own := (own _ _ _ _ A).
  Local Notation ready := (ready _ _ _ _ A).
  Variables freq rdev dtimer close : fundef.
  Hypothesis Ce : Callees ge ready own freq rdev dtimer close.
  Local Notation E := empty_env.
  Local Notation St := (St ge create palloc pcalloc A).
  Local Notation At := (At ge).
  Local Notation foff_cenv := (foff_cenv ge create palloc pcalloc destroy U).

  (** *** Values *)

  Lemma lt_test le m x y t b1 o1 o2 v bb : eval_expr ge E le m (Ebinop Olt (Etempvar x (tptr t)) (Etempvar y (tptr t)) tint) v ->
    le ! x = Some (Vptr b1 o1) -> le ! y = Some (Vptr b1 o2) -> bool_val v tint m = Some bb -> bb = Ptrofs.ltu o1 o2.
  Proof.
    intros H X Y B. inv H; [|match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [pose proof (temp_val _ _ _ _ _ _ _ H X) as ->|pose proof (temp_val _ _ _ _ _ _ _ H Y) as ->]; clear H end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename H into S end.
    unfold sem_binary_operation, sem_cmp in S. cbn in S. unfold cmp_ptr in S. cbn in S. change Archi.ptr64 with true in S. cbn in S.
    destruct (eq_block b1 b1) as [_|N]; [|contradiction]. match type of S with option_map _ (if ?c then _ else _) = _ => destruct c; [|discriminate S] end.
    cbn in S. injection S as <-. destruct (Ptrofs.ltu o1 o2); vm_compute in B; congruence.
  Qed.

  Lemma ne_test le m x y t v1 v2 v bb : eval_expr ge E le m (Ebinop One (Etempvar x (tptr t)) (Etempvar y (tptr t)) tint) v ->
    le ! x = Some v1 -> le ! y = Some v2 -> fits_in v1 0 -> fits_in v2 0 -> bool_val v tint m = Some bb -> (v1 = v2 -> bb = false) /\ (v1 <> v2 -> bb = true).
  Proof.
    intros H X Y F1 F2 B. inv H; [|match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [pose proof (temp_val _ _ _ _ _ _ _ H X) as ->|pose proof (temp_val _ _ _ _ _ _ _ H Y) as ->]; clear H end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename H into S end.
    destruct v1 as [| | | | |b1 o1]; try contradiction. destruct v2 as [| | | | |b2 o2]; try contradiction.
    unfold sem_binary_operation, sem_cmp in S. cbn in S. unfold cmp_ptr in S. cbn in S. change Archi.ptr64 with true in S. cbn in S.
    destruct (eq_block b1 b2) as [<-|N].
    - match type of S with option_map _ (if ?c then _ else _) = _ => destruct c; [|discriminate S] end.
      cbn in S. pose proof (Ptrofs.eq_spec o1 o2) as Q. destruct (Ptrofs.eq o1 o2); cbn in S; injection S as <-; vm_compute in B; injection B as <-; split; congruence.
    - match type of S with option_map _ (if ?c then _ else _) = _ => destruct c; [|discriminate S] end.
      cbn in S. injection S as <-. vm_compute in B. injection B as <-. split; congruence.
  Qed.

  Lemma eq_test le m x y t v1 v2 v bb : eval_expr ge E le m (Ebinop Oeq (Etempvar x (tptr t)) (Etempvar y (tptr t)) tint) v ->
    le ! x = Some v1 -> le ! y = Some v2 -> fits_in v1 0 -> fits_in v2 0 -> bool_val v tint m = Some bb -> (v1 = v2 -> bb = true) /\ (v1 <> v2 -> bb = false).
  Proof.
    intros H X Y F1 F2 B. inv H; [|match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [pose proof (temp_val _ _ _ _ _ _ _ H X) as ->|pose proof (temp_val _ _ _ _ _ _ _ H Y) as ->]; clear H end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename H into S end.
    destruct v1 as [| | | | |b1 o1]; try contradiction. destruct v2 as [| | | | |b2 o2]; try contradiction.
    unfold sem_binary_operation, sem_cmp in S. cbn in S. unfold cmp_ptr in S. cbn in S. change Archi.ptr64 with true in S. cbn in S.
    destruct (eq_block b1 b2) as [<-|N].
    - match type of S with option_map _ (if ?c then _ else _) = _ => destruct c; [|discriminate S] end.
      cbn in S. pose proof (Ptrofs.eq_spec o1 o2) as Q. destruct (Ptrofs.eq o1 o2); cbn in S; injection S as <-; vm_compute in B; injection B as <-; split; congruence.
    - match type of S with option_map _ (if ?c then _ else _) = _ => destruct c; [|discriminate S] end.
      cbn in S. injection S as <-. vm_compute in B. injection B as <-. split; congruence.
  Qed.

  Lemma args1 le m x t s al v0 : eval_exprlist ge E le m (Etempvar x (tptr t) :: nil) (tptr s :: nil) al -> le ! x = Some v0 -> al = [v0].
  Proof.
    intros H X. inv H. match goal with H : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => pose proof (temp_val _ _ _ _ _ _ _ H X) as -> end.
    match goal with H : sem_cast _ (typeof (Etempvar _ _)) _ _ = Some _ |- _ => apply cast_ptr in H; subst end. reflexivity.
  Qed.
  Lemma args0 le m x t s T al v0 : T = tlong \/ T = tulong -> eval_exprlist ge E le m (Etempvar x (tptr t) :: Econst_int (Int.repr 0) tint :: nil) (tptr s :: T :: nil) al ->
    le ! x = Some v0 -> al = [v0; Vlong Int64.zero].
  Proof.
    intros HT H X. inv H. match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => pose proof (temp_val _ _ _ _ _ _ _ H X) as -> end.
    match goal with H : sem_cast _ (typeof (Etempvar _ _)) _ _ = Some _ |- _ => apply cast_ptr in H; subst end.
    match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply const_val in H; subst end.
    match goal with H : sem_cast (Vint _) _ _ _ = Some _ |- _ => destruct HT as [-> | ->]; vm_compute in H; injection H as <-; reflexivity end.
  Qed.

  Lemma fits_0 v n : fits_in v n -> 0 <= n -> fits_in v 0.
  Proof. destruct v; cbn; auto. lia. Qed.
  Lemma apart_nowhere x : apart x nowhere.
  Proof. intros b z _ Y. cbn in Y. lia. Qed.

  (** The value stored by [p->f = x], for a pointer [x]. *)
  Lemma st_temp le m x t s v0 v2 v : eval_expr ge E le m (Etempvar x (tptr t)) v2 -> sem_cast v2 (tptr t) (tptr s) m = Some v -> le ! x = Some v0 -> is v0 (Val.load_result Mint64 v).
  Proof. intros Ev C X. eapply temp_val in Ev; [|exact X]. subst v2. destruct (cast_kept _ _ _ _ _ _ _ C) as [-> Lr]. exact Lr. Qed.
  (** The address of a function. *)
  Lemma st_fun le m id ta tr cc s v2 v bf : eval_expr ge E le m (Evar id (Tfunction ta tr cc)) v2 -> sem_cast v2 (Tfunction ta tr cc) (tptr s) m = Some v ->
    Genv.find_symbol ge id = Some bf -> is (Vptr bf Ptrofs.zero) (Val.load_result Mint64 v).
  Proof.
    intros Ev C Fs. inv Ev. match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X; [match goal with Y : E ! _ = Some _ |- _ => discriminate Y end|] end.
    match goal with X : deref_loc _ _ _ _ _ _ |- _ => inv X; cbn in *; try discriminate end. rewrite Fs in *.
    match goal with X : Some _ = Some _ |- _ => injection X as <- end. vm_compute in C. injection C as <-. reflexivity.
  Qed.

  Ltac lv := cbn [lvp typeof]; rewrite ?foff_cenv; match goal with |- ?l = _ => let r := eval vm_compute in l in change l with r end; reflexivity.
  Ltac temps :=
    match goal with |- Post _ _ _ (State _ _ _ _ (PTree.set ?id ?v ?le) _) =>
      repeat match goal with H : le ! ?x = Some ?w |- _ =>
        first [ assert ((PTree.set id v le) ! x = Some w) by (rewrite PTree.gso; [exact H|vm_compute; discriminate]); clear H | clear H ] end;
      let le' := fresh "le" in set (le' := PTree.set id v le) in *; clearbody le' end.
  Ltac know := match goal with |- Post _ _ _ (State _ _ _ _ (PTree.set ?id ?v ?le) _) => pose proof (PTree.gss id v le) end; temps.
  Ltac seqs := repeat (apply p_seq || apply p_skip).
  Ltac any := apply p_set; let v := fresh "v" in intros v _; temps.
  Ltac find := cbn [In]; repeat first [left; reflexivity|right].
  Ltac at_ := first [eapply at_lvp; [lv|eassumption|eassumption]|eapply at_glob; [rewrite foff_cenv; vm_compute; reflexivity|eassumption]].
  (** Read the known field of entry [i] into a temporary. *)
  Ltac rdi i := apply p_set; let v := fresh "v" in let Ev := fresh "Ev" in intros v Ev;
    eapply (s_rd ge create palloc pcalloc A _ i) in Ev; [|eassumption|at_|exact I|cbn [nth_error]; reflexivity|eassumption|reflexivity|]; [|find]; subst v; know.
  Ltac simp H := change Mptr with Mint64 in H; cbv [upd drop filter clear_of size_chunk Z.leb Z.add Z.compare Pos.compare Pos.compare_cont Pos.add Pos.succ orb app c_head c_buf c_rest c_facts c_old] in H.
  Ltac fits := first [reflexivity|apply andb_true_intro; cbn [size_chunk]; rewrite !Z.leb_le; lia].
  Ltac redo := match goal with H : St _ _ _ |- _ => clear H end; let m := fresh "m" in let HS := fresh "HS" in intros m HS; simp HS.
  (** Store into entry [i], forgetting the field. *)
  Ltac wr D rs j := eapply (s_store ge create palloc pcalloc A _ rs) with (i := j); [eassumption|exact D|at_|cbn [nth_error]; reflexivity|eassumption|reflexivity|fits|]; redo.
  (** Store a known value. *)
  Ltac wrn D rs j Q0 := eapply (s_new ge create palloc pcalloc A _ rs) with (i := j) (Q := Q0); [eassumption|exact D|at_|cbn [nth_error]; reflexivity|eassumption|reflexivity|fits| |]; [|redo].
  Ltac wrb D rs j := eapply (s_bits ge create palloc pcalloc A _ rs) with (i := j); [eassumption|exact D|at_|cbn [nth_error]; reflexivity|eassumption|reflexivity|reflexivity|left; reflexivity|]; redo.
  Ltac pl j d k := exists j; do 3 eexists; exists d, k; split; [cbn [nth_error]; reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|];
    repeat constructor; cbn [size_chunk]; lia.
  Ltac framed D Fr Rd HS := match type of HS with Cells.St _ _ _ _ _ ?rd ?ws _ => match type of Fr with Frame _ _ _ _ ?m' =>
      let H := fresh in assert (H : St rd ws m'); [eapply st_frame; [exact HS|exact D|exact Fr|exact Rd|apply Forall_forall; intros x _; apply apart_nowhere|]|clear HS; rename H into HS] end end.
  Ltac size := cbn [ksize]; lia.

  Variables n : Names.
  Variables (bb : block) (os op ol : ptrofs) (w : list int).
  Hypothesis Ft : Fits n.
  Hypothesis Fq : Genv.find_symbol ge _ngx_posted_events = Some (n_bq n).
  Hypothesis Lt : Ptrofs.ltu op ol = true.
  Local Notation c := (n_c n).
  Local Notation b := (n_b n).

  (** Where the next [r->header_in] comes from. *)
  Definition Source (busy : val) (ex : list cell) : Prop :=
    (busy = Vnullptr /\ n_cb n = b) \/ exists L, fits_in busy 16 /\ In (rg busy 16, L) ex /\ In (0, Mint64, is b) L.
  (** The last event in the queue, if it is not the queue itself, is not one
      of the structs here. *)
  Definition Tail (ex : list cell) : Prop := n_qp n = Vptr (n_bq n) Ptrofs.zero \/ (fits_in (n_qp n) 16 /\ In (rg (n_qp n) 16, []) ex).

  (** In this execution [ngx_http_close_connection(c)] was called, and the
      memory at the end is the one with which it returned. *)
  Definition Closed (m' : mem) : Prop := Enters ge close [c] m'.
  Definition c_done (r' : val) (bh : block) : list cell :=
    (rg r' 1344, init_h (is b)) :: (rg c 224, (0, Mint64, is r') :: (80, Mint64, is (n_lg n)) :: c_facts n) :: c_buf n bb os op ol w ++
    [(rg (n_rev n) 104, [(24, Mint64, is (Vptr bh Ptrofs.zero)); (0, Mint64, is c)])].
  Definition Handed (m' : mem) : Prop :=
    exists br o bh, fits_in (Vptr br o) 1344 /\ Genv.find_symbol ge _ngx_http_process_request_line = Some bh /\ St (fun _ => True) (c_done (Vptr br o) bh) m'.
  Definition PK (v : val) (m' : mem) : Prop := Closed m' \/ Handed m'.

  Fixpoint snds (n : nat) (s : statement) : statement := match n, s with S n, Ssequence _ s => snds n s | _, _ => s end.
  Definition s_rest : statement := Eval cbv [snds fn_body f_ngx_http_set_keepalive] in snds 7 (fn_body f_ngx_http_set_keepalive).
  Definition ws0 busy ex := c_head n ++ c_old n :: c_buf n bb os op ol w ++ c_rest n busy ex.

  Definition c_mid (r' busy : val) (ex : list cell) : list cell :=
    (rg r' 1344, init_h (is b)) :: (rg c 224, (0, Mint64, is r') :: (80, Mint64, is (n_lg n)) :: c_facts n) :: (rg (n_lg n) 80, [(40, Mint64, is (n_cx n))]) :: (rg (n_cx n) 24, []) ::
    c_buf n bb os op ol w ++ c_rest n busy ex.

  Lemma close_runs F le m k K : is_call_cont K -> call_cont k = K -> (ksize K <= ksize k)%nat -> le ! _c = Some c ->
    Post ge K PK (State F (Ssequence (Scall None (Evar _ngx_http_close_connection (Tfunction (tptr tconn :: nil) tvoid cc_default)) (Etempvar _c (tptr tconn) :: nil)) (Sreturn None)) k E le m).
  Proof.
    intros CK Kk Ks Hc. seqs. apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (ce_close _ _ _ _ _ _ _ Ce) Ef Ff) as ->. eapply args1 in Ea; [|eassumption]. subst args.
    apply p_use; [size|]. intros v m1 R. seqs. apply p_return0. rewrite Kk. apply p_ret. left. eexists _, _, _. split; [|exact R]. exact I.
  Qed.

  Lemma dj_drop a (x : region) l : Dj (a ++ x :: l) -> Dj (a ++ l) /\ Forall (fun y => apart y x) (a ++ l).
  Proof.
    intros D. eapply dj_perm in D; [|apply Permutation_sym, Permutation_middle]. inv D. split; [assumption|].
    eapply Forall_impl; [|eassumption]. intros y. apply apart_sym.
  Qed.

  Lemma st_in rd ws m x L : St rd ws m -> In (x, L) ws -> own m x /\ Facts m x L.
  Proof. intros H I. apply In_nth_error in I. destruct I as [j I]. exact (st_nth _ _ _ _ _ _ _ _ _ _ _ H I). Qed.
  Lemma facts_incl m x L L' : incl L' L -> Facts m x L -> Facts m x L'.
  Proof. unfold Facts. rewrite !Forall_forall. auto. Qed.

  Lemma st_weak rd ws ws' m : St rd ws m -> Forall (fun w' : cell => exists L, In (fst w', L) ws /\ incl (snd w') L) ws' -> St rd ws' m.
  Proof.
    intros H I. split; [exact (proj1 H)|]. rewrite Forall_forall in *. intros [x L'] Ix. destruct (I _ Ix) as (L & Iw & Il). cbn [fst snd] in *.
    destruct (st_in _ _ _ _ _ H Iw) as [Ox Fx]. split; [exact Ox|exact (facts_incl _ _ _ _ Il Fx)].
  Qed.

  (** [ngx_http_create_request(c)] in the middle of the function. *)
  Definition w_new (r2 : val) (l : list cell) : list cell :=
    (rg r2 1344, init_h (is b)) :: (rg c 224, (80, Mint64, is (n_lg n)) :: (0, Mint64, is (n_hc n)) :: c_facts n) :: (rg (n_lg n) 80, [(40, Mint64, is (n_cx n))]) :: (rg (n_cx n) 24, []) :: l.
  Lemma create_use busy l m K r2 m' : let ws := (rg c 224, (0, Mint64, is (n_hc n)) :: (80, Mint64, is (n_lg n)) :: c_facts n) :: (rg (n_lg n) 80, [(40, Mint64, is (n_cx n))]) :: (rg (n_cx n) 24, []) :: l in
    St ready ws m -> Dj (map fst ws) -> In (rg (n_hc n) 56, [(16, Mint64, is busy)]) l -> Source busy l -> is_call_cont K ->
    ran ge K (Callstate (Internal f_ngx_http_create_request) [c] K m) r2 m' ->
    r2 = Vnullptr \/ (fits_in r2 1344 /\ St (fun _ => True) (w_new r2 l) m' /\ Dj (map fst (w_new r2 l))).
  Proof.
    intros ws HS D Ih So CK R. destruct Ft as [Fr Fc Fl Fx Fb Fh Fv Fw Fp].
    destruct (st_nth _ _ _ _ _ _ _ _ 0 _ _ HS eq_refl) as [Oc Lc]. destruct (st_nth _ _ _ _ _ _ _ _ 1 _ _ HS eq_refl) as [Ol Ll]. destruct (st_nth _ _ _ _ _ _ _ _ 2 _ _ HS eq_refl) as [Ox _].
    destruct (st_in _ _ _ _ _ HS (or_intror (or_intror (or_intror Ih)))) as [Oh Lh].
    assert (Hl : Forall (fun w => own m (fst w) /\ Facts m (fst w) (snd w)) l) by (destruct HS as [_ H]; subst ws; repeat (apply Forall_inv_tail in H); exact H).
    pose proof D as D'. subst ws. cbn [map fst] in D. inv D. match goal with H : ForallOrdPairs _ _ |- _ => inv H end. match goal with H : ForallOrdPairs _ _ |- _ => inv H end.
    repeat match goal with H : Forall _ (_ :: _) |- _ => inv H end.
    assert (En : Entry ready own m c (n_lg n) (n_cx n)).
    { split; auto. - exact (proj1 HS). - eapply facts_incl; [|exact Lc]. intros x [<-|[]]. find. }
    assert (Sr : Src own m c (is b)).
    { right. exists (n_hc n), busy, (n_cb n), b. split; [reflexivity|]. split; [exact Oc|]. split; [exact Fc|]. split; [eapply facts_incl; [|exact Lc]; intros x [<-|[<-|[]]]; find|].
      split; [exact Oh|]. split; [exact Fh|]. split; [exact Lh|]. destruct So as [[-> ->]|(L & Fz & Iz & Ib)]; [left; auto|right].
      destruct (st_in _ _ _ _ _ HS (or_intror (or_intror (or_intror Iz)))) as [Oz Lz]. split; [exact Oz|]. split; [exact Fz|]. eapply facts_incl; [|exact Lz]. intros x [<-|[]]. exact Ib. }
    assert (Kp : Kept ge create palloc pcalloc A m c (n_lg n) (n_cx n) ((0, Mint64, is (n_hc n)) :: c_facts n) l).
    { split; [eapply facts_incl; [|exact Lc]; intros x Ix; cbn in *; tauto|reflexivity|exact Hl|]. rewrite Forall_forall in *.
      intros w0 Iw. apply (in_map fst) in Iw. repeat split; apply apart_sym; auto. }
    destruct (create_runs _ _ _ _ _ U A _ _ _ _ _ _ _ _ CK En Sr Kp _ _ R) as [->|(br & o & -> & Fn & Wn & An)]; [left; reflexivity|right].
    split; [exact Fn|]. split; [split; [exact I|exact Wn]|]. unfold w_new. cbn [map fst]. constructor; [|exact D'].
    clear - An. change (Forall (apart (rg (Vptr br o) 1344)) (map fst (after c (n_lg n) (n_cx n) ((0, Mint64, is (n_hc n)) :: c_facts n) l))). rewrite Forall_forall in *.
    intros x Ix. apply in_map_iff in Ix. destruct Ix as (y & <- & Iy). apply apart_sym. exact (An y Iy).
  Qed.

  Theorem rest_runs busy ex m0 le k K : is_call_cont K -> call_cont k = K -> (ksize K <= ksize k)%nat ->
    le ! _r = Some (n_r n) -> le ! _c = Some c -> le ! _rev = Some (n_rev n) -> le ! _hc = Some (n_hc n) -> le ! _b = Some b ->
    Dj (map fst (ws0 busy ex)) -> St ready (ws0 busy ex) m0 -> Source busy ex -> Tail ex ->
    Post ge K PK (State f_ngx_http_set_keepalive s_rest k E le m0).
  Proof.
    intros CK Kk Ks Hr Hc Hrev Hhc Hb D HS Src0 Tl. destruct Ft as [Fr Fc Fl Fx Fb Fh Fv Fw Fp].
    pose proof (al_ready_store _ _ _ _ A) as Rs.
    unfold s_rest. set (F := f_ngx_http_set_keepalive). unfold ws0 in *. unfold c_head, c_old, c_buf, c_rest, c_facts in D; cbn [app map fst] in D. simp HS.
    (* r->keepalive = 0 *)
    seqs. wrb D Rs 3%nat.
    (* ngx_http_free_request(r, 0) *)
    seqs. apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (ce_free _ _ _ _ _ _ _ Ce) Ef Ff) as ->. clear Ef Ff vf.
    eapply args0 in Ea; [|auto|eassumption]. subst args. apply p_use; [size|]. intros v m1 R. apply (call_fd _ _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
    match type of HS with St _ (?x0 :: ?x1 :: ?x2 :: ?x3 :: ?l) _ => destruct (dj_drop [fst x0; fst x1; fst x2] (fst x3) (map fst l) D) as [D1 Ar]; pose (ws1 := x0 :: x1 :: x2 :: l);
      pose proof (st_nth _ _ _ _ _ _ _ _ 0 _ _ HS eq_refl) as [Oc Lc]; pose proof (st_nth _ _ _ _ _ _ _ _ 1 _ _ HS eq_refl) as [Ol Ll];
      pose proof (st_nth _ _ _ _ _ _ _ _ 2 _ _ HS eq_refl) as [Ox _]; pose proof (st_nth _ _ _ _ _ _ _ _ 3 _ _ HS eq_refl) as [Or Lr] end.
    assert (Q1 : ready m1 /\ Frame own (rg (n_r n) 1344) [rgo (n_lg n) 64 8; rgo (n_cx n) 0 24; rgo c 216 4] m m1).
    { eapply (ce_free_ok _ _ _ _ _ _ _ Ce); [exact (proj1 HS)|exact Or|exact Oc|exact Ol|exact Ox| | | |exact R]; repeat constructor; first [exact (Forall_inv Lr)|exact (Forall_inv Lc)|exact (Forall_inv Ll)]. }
    destruct Q1 as [Rd1 Fr1].
    assert (HS1 : St ready ws1 m1).
    { eapply (st_frame _ _ _ _ _ _ ws1); [|exact D1|exact Fr1|exact Rd1| |].
      - eapply st_incl; [|exact HS]. intros x Ix. repeat (destruct Ix as [<-|Ix]; [find|]). do 10 right. exact Ix.
      - clear - Ar. apply Forall_forall. intros x Ix. rewrite Forall_forall in Ar. apply Ar. exact (in_map fst ws1 x Ix).
      - repeat apply Forall_cons; [pl 1%nat 64 8|pl 2%nat 0 24|pl 0%nat 216 4|apply Forall_nil]. }
    subst ws1. cbn [app map fst] in D1. clear HS Oc Lc Ol Ll Ox Or Lr Ar Fr1 Rd1 R D. rename HS1 into HS. simp HS.
    cbn [set_opttemp].
    (* c->data = hc *)
    seqs. wrn D1 Rs 0%nat (is (n_hc n)). { intros ? ? Ev C. eapply st_temp; eassumption. }
    (* ngx_handle_read_event(rev, 0) *)
    seqs. apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (ce_rdev _ _ _ _ _ _ _ Ce) Ef Ff) as ->. clear Ef Ff vf.
    eapply args0 in Ea; [|auto|eassumption]. subst args. apply p_use; [size|]. intros v1 m3 R. apply (call_fd _ _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
    eapply (ce_rdev_ok _ _ _ _ _ _ _ Ce) in R; [|exact (proj1 HS)|exact (proj1 (st_nth _ _ _ _ _ _ _ _ 6 _ _ HS eq_refl))]. destruct R as [Rd1 Fr1].
    framed D1 Fr1 Rd1 HS. { apply Forall_cons; [pl 6%nat 8 96|apply Forall_nil]. }
    clear Fr1 Rd1. cbn [set_opttemp]. temps. seqs. apply p_if. intros _ bz _ _. destruct bz; [apply close_runs; try assumption; size|].
    (* wev *)
    seqs. rdi 0%nat. seqs. wr D1 Rs 7%nat.
    (* if (b->pos < b->last) *)
    seqs. rdi 3%nat. seqs. rdi 3%nat. seqs. apply p_if. intros vt bz Ev Bv. eapply lt_test in Ev; [|eassumption|eassumption|exact Bv]. rewrite Lt in Ev. subst bz. clear vt Bv.
    seqs. rdi 0%nat. seqs. wr D1 Rs 1%nat.
    (* r = ngx_http_create_request(c) *)
    seqs. apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (ce_create _ _ _ _ _ _ _ Ce) Ef Ff) as ->. clear Ef Ff vf.
    eapply args1 in Ea; [|eassumption]. subst args. apply p_use; [size|]. intros r2 mr R.
    eapply create_use in R; [|exact HS|exact D1|find| |exact I].
    2: { destruct Src0 as [So|(L & Fz & Iz & Ib)]; [left; exact So|right; exists L]. split; [exact Fz|]. split; [do 6 right; exact Iz|exact Ib]. }
    cbn [set_opttemp]. know. seqs. apply p_set. intros v2 Ev. eapply temp_val in Ev; [|eassumption]. subst v2. know. seqs.
    apply p_if. intros vt bz Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. destruct Ev as [Tn Tp].
    destruct bz; [apply close_runs; try assumption; size|]. destruct R as [->|(Fn & HS2 & D2)]; [discriminate (Tn eq_refl)|].
    clear HS D1 Tn Tp Bv vt. rename HS2 into HS. unfold w_new, c_facts in HS, D2. cbn [map fst] in D2.
    pose proof (fun m y ch b0 z v m' (_ : True) (_ : own m y) (_ : forall i, z <= i < z + size_chunk ch -> inr y b0 i) (_ : Mem.store ch m b0 z v = Some m') => I) as Rt.
    (* r->pipeline = 1 *)
    seqs. eapply (s_bits ge create palloc pcalloc A _ Rt) with (i := 0%nat) (L' := init_h (is b)); [exact HS|exact D2|at_|cbn [nth_error]; reflexivity|eassumption|reflexivity|reflexivity| |].
    { left. vm_compute. reflexivity. }
    redo.
    (* c->data = r, c->sent, c->destroyed, c->pipeline *)
    seqs. wrn D2 Rt 1%nat (is r2). { intros ? ? Ev C. eapply st_temp; eassumption. }
    seqs. wr D2 Rt 1%nat. seqs. wrb D2 Rt 1%nat. seqs. wrb D2 Rt 1%nat.
    seqs. any. seqs.
    match goal with |- Post _ _ _ (State _ _ ?k0 _ _ _) =>
      assert (Rest : forall l2 m2, l2 ! _rev = Some (n_rev n) -> St (fun _ => True) (c_mid r2 busy ex) m2 -> Post ge K PK (State F Sskip k0 E l2 m2)) end.
    2: { apply p_if. intros _ bz _ _. destruct bz; [|apply Rest; assumption].
         apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
         pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (ce_timer _ _ _ _ _ _ _ Ce) Ef Ff) as ->. clear Ef Ff vf.
         eapply args1 in Ea; [|eassumption]. subst args. apply p_use; [size|]. intros vt4 mt4 R. apply (call_fd _ _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
         destruct (st_nth _ _ _ _ _ _ _ _ 1 _ _ HS eq_refl) as [Oc Lc]. destruct (st_nth _ _ _ _ _ _ _ _ 7 _ _ HS eq_refl) as [Ov _].
         eapply (ce_timer_ok _ _ _ _ _ _ _ Ce _ c _ (n_wev n)) in R; [|exact Oc|exact Ov|eapply facts_incl; [|exact Lc]; intros x [<-|[<-|[]]]; find].
         framed D2 R I HS. { apply Forall_cons; [pl 7%nat 8 96|apply Forall_cons; [pl 8%nat 0 88|apply Forall_nil]]. }
         cbn [set_opttemp]. apply Rest; assumption. }
    clear HS. repeat match goal with H : _ ! _ = Some _ |- _ => clear H end. intros lz mz Hrev HS. unfold c_mid, c_facts in HS.
    (* rev->handler *)
    destruct (ce_prl _ _ _ _ _ _ _ Ce) as [bh Fh2].
    seqs. wrn D2 Rt 7%nat (is (Vptr bh Ptrofs.zero)). { intros ? ? Ev C. eapply st_fun; eassumption. }
    seqs. any. seqs.
    assert (Fin : forall m4, St (fun _ => True) (c_done r2 bh) m4 -> PK Vundef m4).
    { intros mf H4. right. destruct r2 as [| | | | |br o]; try contradiction. exists br, o, bh. auto. }
    apply p_if. intros _ bz _ _. destruct bz.
    2: { seqs. apply p_return0. rewrite ?Kk. cbn [call_cont]. rewrite ?Kk. apply p_ret. apply Fin. eapply st_weak; [exact HS|]. repeat apply Forall_cons; try apply Forall_nil; eexists; (split; [cbn [fst]; find|cbn [snd]; intros x Ix; cbn [In] in Ix |- *; tauto]). }
    assert (Fbq : fits_in (Vptr (n_bq n) Ptrofs.zero) 16) by (vm_compute; discriminate).
    seqs. wrb D2 Rt 7%nat.
    seqs. rdi 9%nat. seqs. wrn D2 Rt 7%nat (is (n_qp n)). { intros ? ? Ev C. eapply st_temp; eassumption. }
    seqs. rdi 7%nat. seqs.
    (* prev->next: the last event of the queue, or the queue *)
    match goal with |- Post _ _ _ (State _ _ ?k0 _ ?l0 _) =>
      match type of HS with Cells.St _ _ _ _ _ _ ?ws _ => assert (Last : forall m2, St (fun _ => True) ws m2 -> Post ge K PK (State F Sskip k0 E l0 m2)) end end.
    2: { destruct Tl as [Eq|[Fqp Iq]].
         - rewrite Eq in *. eapply (s_keep ge create palloc pcalloc A _ Rt); [exact HS|exact D2|at_| |exact Fbq|reflexivity|reflexivity| |exact Last]; [do 9 right; left; reflexivity|reflexivity].
         - eapply (s_keep ge create palloc pcalloc A _ Rt); [exact HS|exact D2|at_| |exact Fqp|reflexivity|reflexivity| |exact Last]; [do 10 right; exact Iq|reflexivity]. }
    clear HS. intros mw HS.
    seqs. wr D2 Rt 7%nat. seqs. wr D2 Rt 9%nat.
    seqs. apply p_return0. cbn [call_cont]. rewrite ?Kk. apply p_ret. apply Fin. eapply st_weak; [exact HS|]. repeat apply Forall_cons; try apply Forall_nil; eexists; (split; [cbn [fst]; find|cbn [snd]; intros x Ix; cbn [In] in Ix |- *; tauto]).
  Qed.

  (** *** From the entry to the choice of the buffer *)

  Definition s_pick : statement := Eval cbv [snds fn_body f_ngx_http_set_keepalive] in match snds 6 (fn_body f_ngx_http_set_keepalive) with Ssequence s _ => s | s => s end.

  (** What the block [if (b->pos < b->last) { if (b != c->buffer) ... }] is
      asked to reach. *)
  Definition Picks (ex : list cell) (busy : val) : Prop :=
    forall le m k, le ! _r = Some (n_r n) -> le ! _c = Some c -> le ! _rev = Some (n_rev n) -> le ! _hc = Some (n_hc n) -> le ! _b = Some b ->
      St ready (ws0 busy ex) m -> forall K, (ksize K <= ksize k)%nat ->
      (forall busy' ex' le' m', le' ! _r = Some (n_r n) -> le' ! _c = Some c -> le' ! _rev = Some (n_rev n) -> le' ! _hc = Some (n_hc n) -> le' ! _b = Some b ->
         Dj (map fst (ws0 busy' ex')) -> St ready (ws0 busy' ex') m' -> Source busy' ex' -> Tail ex' -> Post ge K PK (State f_ngx_http_set_keepalive Sskip k E le' m')) ->
      Post ge K PK (State f_ngx_http_set_keepalive s_pick k E le m).

  Theorem keep_runs busy ex m0 K : is_call_cont K -> Dj (map fst (ws0 busy ex)) -> St ready (ws0 busy ex) m0 -> Picks ex busy ->
    Post ge K PK (Callstate (Internal f_ngx_http_set_keepalive) [n_r n] K m0).
  Proof.
    intros CK D HS Pk. pose proof (al_ready_store _ _ _ _ A) as Rs. pose proof D as D0. unfold ws0 in HS, D. unfold c_head, c_old, c_buf, c_rest, c_facts in D; cbn [app map fst] in D. simp HS.
    destruct Ft as [Fr Fc Fl Fx Fb Fh Fv Fw Fp].
    apply p_entry. intros e le m1 En. inv En.
    match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end. rename m1 into m0.
    match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [f_ngx_http_set_keepalive fn_params bind_parameter_temps] in H; injection H as H end.
    assert (Hr : le ! _r = Some (n_r n)) by (subst le; reflexivity). match goal with H : _ = le |- _ => clear H end.
    repeat match goal with H : list_norepet _ |- _ => clear H | H : list_disjoint _ _ |- _ => clear H end.
    change (fn_body f_ngx_http_set_keepalive) with (Ssequence (Sset _c (Efield (Ederef (Etempvar _r (tptr treq)) treq) _connection (tptr tconn))) (snds 1 (fn_body f_ngx_http_set_keepalive))).
    cbn [snds fn_body f_ngx_http_set_keepalive]. fold s_rest. fold s_pick. set (F := f_ngx_http_set_keepalive).
    seqs. rdi 3%nat. seqs. rdi 0%nat. seqs. any. seqs. any. seqs. any. seqs. rdi 0%nat. seqs. wr D Rs 1%nat. seqs. rdi 3%nat. seqs. rdi 3%nat.
    apply p_skip, p_seq. eapply Pk; try eassumption; [cbn [ksize]; lia|].
    intros busy' ex' le' m' ? ? ? ? ? D' HS' So Tl. apply p_skip. eapply rest_runs; try eassumption; [exact (is_call_same K CK)|lia].
  Qed.

  (** *** The connection's own buffer *)

  Lemma pick_own ex : Tail ex -> n_cb n = b -> Dj (map fst (ws0 Vnullptr ex)) -> Picks ex Vnullptr.
  Proof.
    intros Tl Cb D le m k Hr Hc Hrev Hhc Hb HS K Ks H. destruct Ft as [Fr Fc Fl Fx Fb Fh Fv Fw Fp]. pose proof HS as HS0. unfold ws0 in HS. simp HS.
    unfold s_pick. set (F := f_ngx_http_set_keepalive).
    seqs. rdi 4%nat. seqs. rdi 4%nat. seqs. apply p_if. intros vt bz Ev Bv. eapply lt_test in Ev; [|eassumption|eassumption|exact Bv]. rewrite Lt in Ev. subst bz. clear vt Bv.
    seqs. rdi 0%nat. seqs. apply p_if. intros vt bz Ev Bv. eapply ne_test in Ev; [|eassumption|eassumption|exact (fits_0 _ _ Fb ltac:(lia))|rewrite Cb; exact (fits_0 _ _ Fb ltac:(lia))|exact Bv].
    destruct Ev as [Eb _]. rewrite (Eb (eq_sym Cb)). eapply H; try eassumption. left. auto.
  Qed.

  (** *** A large buffer: the chain [hc->busy] (IV238) *)

  Section Large.
    Local Notation pl := (n_pl n).
    Notation tch := (Tstruct _ngx_chain_s noattr).
    (** The links of [hc->busy], each with its buffer.  A link that the loop
        has passed keeps [buf], and its [next] is rewritten. *)
    Definition nx (ls : list (val * val)) : val := match ls with [] => Vnullptr | p :: _ => fst p end.
    Definition vis (p : val * val) : cell := (rg (fst p) 16, [(0, Mint64, is (snd p))]).
    Fixpoint todo (ls : list (val * val)) : list cell :=
      match ls with [] => [] | p :: ls => (rg (fst p) 16, [(0, Mint64, is (snd p)); (8, Mint64, is (nx ls))]) :: todo ls end.
    Lemma todo_fst ls : map fst (todo ls) = map fst (map vis ls).
    Proof. induction ls as [|p ls IH]; cbn; congruence. Qed.

    (** Other regions: at least the buffers of the chain that are not [b]. *)
    Variable T : list cell.
    Variable all : list (val * val).
    Definition links : Prop := forall p, In p all -> fits_in (fst p) 16 /\ (snd p = b \/ (snd p <> b /\ fits_in (snd p) 80 /\ In (rg (snd p) 80, []) T)).
    Definition exl (Lp : list fact) (ls1 ls2 : list (val * val)) : list cell := (rg pl 80, Lp) :: map vis ls1 ++ todo ls2 ++ T.
    Lemma exl_fst Lp Lp' ls1 ls2 ls3 ls4 busy : ls1 ++ ls2 = ls3 ++ ls4 -> map fst (ws0 busy (exl Lp ls1 ls2)) = map fst (ws0 busy (exl Lp' ls3 ls4)).
    Proof.
      intros E0. assert (Key : map fst (map vis ls1 ++ todo ls2 ++ T) = map fst (map vis ls3 ++ todo ls4 ++ T)).
      { rewrite !map_app, !todo_fst, !app_assoc, <- !map_app, E0. reflexivity. }
      unfold ws0, exl, c_rest, c_head, c_buf. cbn [app map]. rewrite Key. reflexivity.
    Qed.
    (** The link of [b]: still ahead, or freed and first in the pool's
        list. *)
    Inductive seen (ls2 : list (val * val)) : list fact -> Prop :=
    | S_no pre l post : ls2 = pre ++ (l, b) :: post -> (forall p, In p (pre ++ post) -> snd p <> b) -> seen ls2 []
    | S_yes l : In (l, b) all -> (forall p, In p ls2 -> snd p <> b) -> seen ls2 [(48, Mint64, is l)].

    Lemma exl_pass busy Lp ls1 p ls2 m : St ready (ws0 busy (exl Lp ls1 (p :: ls2))) m -> St ready (ws0 busy (exl Lp (ls1 ++ [p]) ls2)) m.
    Proof.
      intros H. eapply st_weak; [exact H|]. apply Forall_forall. intros x Ix. unfold ws0, exl, c_rest in *. rewrite map_app in Ix. cbn [map app] in Ix. rewrite <- app_assoc in Ix.
      cbn [todo app]. 
      assert (X : vis p = x \/ In x (c_head n ++ c_old n :: c_buf n bb os op ol w ++ c_rest n busy ((rg pl 80, Lp) :: map vis ls1 ++ todo (p :: ls2) ++ T))).
      { unfold c_rest. cbn [todo app]. repeat (rewrite in_app_iff in * || cbn [In app] in *). tauto. }
      destruct X as [<-|X].
      - exists [(0, Mint64, is (snd p)); (8, Mint64, is (nx ls2))]. split; [|intros y [<-|[]]; left; reflexivity]. repeat (rewrite in_app_iff || cbn [In]). tauto.
      - exists (snd x). split; [|apply incl_refl]. rewrite <- surjective_pairing. exact X.
    Qed.

    Lemma in_exl busy Lp ls1 ls2 x : In x T -> In x (ws0 busy (exl Lp ls1 ls2)).
    Proof. intros H. unfold ws0, exl, c_rest. repeat (rewrite in_app_iff || cbn [In]). tauto. Qed.
    Lemma in_vis busy Lp ls1 ls2 p : In p ls1 -> In (vis p) (ws0 busy (exl Lp ls1 ls2)).
    Proof. intros H. apply (in_map vis) in H. unfold ws0, exl, c_rest. repeat (rewrite in_app_iff || cbn [In]). tauto. Qed.
    Lemma in_todo busy Lp ls1 ls2 p : In (rg (fst p) 16, [(0, Mint64, is (snd p)); (8, Mint64, is (nx ls2))]) (ws0 busy (exl Lp ls1 (p :: ls2))).
    Proof. unfold ws0, exl, c_rest. cbn [todo]. repeat (rewrite in_app_iff || cbn [In]). tauto. Qed.

    Ltac rdn H := apply p_set; let v := fresh "v" in let Ev := fresh "Ev" in intros v Ev;
      let j := fresh "j" in let Ij := fresh "Ij" in destruct (In_nth_error _ _ H) as [j Ij];
      eapply (s_rd ge create palloc pcalloc A _ j) in Ev; [|eassumption|at_|exact I|exact Ij|eassumption|reflexivity|]; [|find]; clear j Ij; subst v; know.

    Hypothesis Hall : links.

    Definition s_while : statement := Eval cbv [s_pick] in
      match s_pick with
      | Ssequence _ (Ssequence _ (Sifthenelse _ (Ssequence _ (Sifthenelse _ (Ssequence (Ssequence _ s) _) _)) _)) => s
      | s => s end.
    Definition s_body : statement := Eval cbv in match s_while with Sloop (Ssequence _ s) _ => s | s => s end.
    Definition s_link : statement := Eval cbv [s_pick] in
      match s_pick with
      | Ssequence _ (Ssequence _ (Sifthenelse _ (Ssequence _ (Sifthenelse _ (Ssequence _ s) _)) _)) => s
      | s => s end.

    Lemma loop_runs busy k K : (ksize K <= ksize k)%nat -> Dj (map fst (ws0 busy (exl [] [] all))) ->
      (forall le' m' l, le' ! _r = Some (n_r n) -> le' ! _c = Some c -> le' ! _rev = Some (n_rev n) -> le' ! _hc = Some (n_hc n) -> le' ! _b = Some b ->
         In (l, b) all -> St ready (ws0 busy (exl [(48, Mint64, is l)] all [])) m' -> Post ge K PK (State f_ngx_http_set_keepalive Sskip k E le' m')) ->
      forall ls2 ls1 Lp le m, all = ls1 ++ ls2 -> seen ls2 Lp ->
        le ! _r = Some (n_r n) -> le ! _c = Some c -> le ! _rev = Some (n_rev n) -> le ! _hc = Some (n_hc n) -> le ! _b = Some b -> le ! _cl = Some (nx ls2) ->
        St ready (ws0 busy (exl Lp ls1 ls2)) m -> Post ge K PK (State f_ngx_http_set_keepalive s_while k E le m).
    Proof.
      intros Ks D Out. pose proof (al_ready_store _ _ _ _ A) as Rs. destruct Ft as [Fr Fc Fl Fx Fb Fh Fv Fw Fp].
      change s_while with (Swhile (Etempvar _cl (tptr tch)) s_body).
      induction ls2 as [|p ls2 IH]; intros ls1 Lp le m Eall Sn Hr Hc Hrev Hhc Hb Hcl HS; apply p_while; intros v bz Ev Bv; eapply temp_val in Ev; try exact Hcl; subst v.
      - pose proof (proj1 (ptr_true _ _ _ _ Bv) eq_refl). subst bz. rewrite app_nil_r in Eall. subst ls1.
        inv Sn; [destruct pre; discriminate|]. eapply Out; eassumption.
      - destruct (Hall p) as [Fln Bf]; [rewrite Eall; apply in_or_app; right; left; reflexivity|].
        pose proof (proj2 (ptr_true _ _ _ _ Bv) (fits_0 _ _ Fln ltac:(lia))). subst bz. clear Bv. cbn [nx] in Hcl.
        assert (Dq : forall Lq, Dj (map fst (ws0 busy (exl Lq (ls1 ++ [p]) ls2)))).
        { intros Lq. rewrite (exl_fst Lq [] (ls1 ++ [p]) ls2 [] all busy); [exact D|]. rewrite Eall, <- app_assoc. reflexivity. }
        unfold s_body. set (F := f_ngx_http_set_keepalive) in *.
        pose proof (in_todo busy Lp ls1 ls2 p) as Ip.
        seqs. apply p_set. intros v Ev. eapply temp_val in Ev; [|eassumption]. subst v. know. seqs. rdn Ip. seqs. rdn Ip.
        apply exl_pass in HS. clear Ip. pose proof (in_vis busy Lp (ls1 ++ [p]) ls2 p ltac:(apply in_or_app; right; left; reflexivity)) as Ip. unfold vis in Ip.
        seqs. apply p_if. intros vt bz Ev Bv.
        eapply eq_test in Ev; [|eassumption|eassumption| |exact (fits_0 _ _ Fb ltac:(lia))|exact Bv]; [|destruct Bf as [-> |(_ & Fz & _)]; [exact (fits_0 _ _ Fb ltac:(lia))|exact (fits_0 _ _ Fz ltac:(lia))]].
        clear Bv vt. destruct Bf as [Eb|(Nb & Fbf & Ibf)].
        + rewrite (proj1 Ev Eb). clear Ev.
          assert (X : Lp = [] /\ forall q, In q ls2 -> snd q <> b).
          { inversion Sn as [pre l post E1 F1 E2|l I1 F1 E2]; subst Lp; [|destruct (F1 p (or_introl eq_refl) Eb)].
            split; [reflexivity|]. destruct pre as [|q pre]; cbn [app] in E1; injection E1 as Ep El; [subst ls2; exact F1|]. subst q. destruct (F1 p (or_introl eq_refl) Eb). }
          destruct X as [-> Nb].
          seqs. rdi 0%nat. seqs. any. seqs.
          eapply (s_keep ge create palloc pcalloc A _ Rs); [exact HS|exact (Dq _)|at_|exact Ip|exact Fln|reflexivity|reflexivity|reflexivity|]. clear HS. intros mb HS.
          seqs. rdi 0%nat. seqs.
          eapply (s_new ge create palloc pcalloc A _ Rs) with (i := 10%nat) (Q := is (fst p)); [exact HS|exact (Dq _)|at_|reflexivity|exact Fp|reflexivity|reflexivity|intros ? ? Ev C; eapply st_temp; eassumption|].
          clear HS. intros mc HS. change (St ready (ws0 busy (exl [(48, Mint64, is (fst p))] (ls1 ++ [p]) ls2)) mc) in HS.
          apply p_skip. repeat apply p_continue. apply p_again; [auto|]. eapply IH; try eassumption; [rewrite Eall, <- app_assoc; reflexivity|].
          apply S_yes; [|exact Nb]. rewrite Eall, <- Eb, <- surjective_pairing. apply in_or_app. right. left. reflexivity.
        + rewrite (proj2 Ev Nb). clear Ev.
          assert (Sn' : seen ls2 Lp).
          { inversion Sn as [pre l post E1 F1 E2|l I1 F1 E2]; subst Lp; [|apply S_yes; [assumption|intros q Iq; exact (F1 q (or_intror Iq))]].
            destruct pre as [|q pre]; cbn [app] in E1; injection E1 as Ep El; [destruct (Nb (f_equal snd Ep))|].
            eapply S_no; [exact El|]. intros p0 I0. apply F1. right. exact I0. }
          pose proof (in_exl busy Lp (ls1 ++ [p]) ls2 _ Ibf) as Jbf.
          assert (Jhc : In (rg (n_hc n) 56, [(16, Mint64, is busy)]) (ws0 busy (exl Lp (ls1 ++ [p]) ls2))) by (do 6 right; left; reflexivity).
          assert (Kp : forall a1 a2 k0 l0 m0 d x nn L, At l0 m0 a1 x d Full -> In (rg x nn, L) (ws0 busy (exl Lp (ls1 ++ [p]) ls2)) -> fits_in x nn -> access_mode (typeof a1) = By_value Mint64 ->
             ((0 <=? d) && (d + 8 <=? nn))%bool = true -> drop d Mint64 L = L -> St ready (ws0 busy (exl Lp (ls1 ++ [p]) ls2)) m0 ->
             (forall m1, St ready (ws0 busy (exl Lp (ls1 ++ [p]) ls2)) m1 -> Post ge K PK (State F Sskip k0 E l0 m1)) -> Post ge K PK (State F (Sassign a1 a2) k0 E l0 m0)).
          { intros. eapply (s_keep ge create palloc pcalloc A _ Rs); try eassumption; exact (Dq _). }
          Ltac kpt Kp J := eapply Kp; [at_|exact J|eassumption|reflexivity|reflexivity|reflexivity|eassumption|]; match goal with H : Cells.St _ _ _ _ _ _ _ _ |- _ => clear H end; let m := fresh "m" in let HS := fresh "HS" in intros m HS.
          seqs. rdn Ip. seqs. any. seqs. kpt Kp Jbf. seqs. any. seqs. kpt Kp Jbf. seqs. any. seqs. kpt Kp Ip. seqs. kpt Kp Jhc.
          apply p_again; [auto|]. eapply IH; try eassumption. rewrite Eall, <- app_assoc. reflexivity.
    Qed.

    (** After the loop: the pool's list starts with the link of [b], and
        [ngx_alloc_chain_link] hands out that very link. *)
    Definition w_link busy Lp l Ll : list cell := ws0 busy ((rg pl 80, Lp) :: (rg l 16, Ll) :: T).
    Lemma after_loop busy l m Lp : In (l, b) all -> Dj (map fst (ws0 busy (exl [] [] all))) -> St ready (ws0 busy (exl Lp all [])) m ->
      St ready (w_link busy Lp l [(0, Mint64, is b)]) m /\ Dj (map fst (w_link busy Lp l [])).
    Proof.
      intros I0 D HS. split.
      - eapply st_incl; [|exact HS]. apply (in_map vis) in I0. unfold vis at 1 in I0. cbn [fst snd] in I0. intros x Ix. unfold w_link, ws0, exl, c_rest in *. repeat (rewrite in_app_iff in * || cbn [In todo] in * ).
        intuition (subst; auto).
      - apply in_split in I0. destruct I0 as (M1 & M2 & Ea). rewrite (exl_fst [] Lp [] all all [] busy) in D by (rewrite app_nil_r; reflexivity). rewrite Ea in D.
        apply (dj_mid (map fst (ws0 busy [(rg pl 80, [])])) (map fst (map vis M1)) (map fst (map vis M2)) (map fst T) (rg l 16)).
        unfold ws0, exl, c_rest, c_head, c_buf in D |- *. cbn [todo app map fst] in D |- *. rewrite !map_app in D. cbn [map] in D. rewrite <- app_assoc in D. exact D.
    Qed.

    Lemma chain_runs busy l m K : is_call_cont K -> fits_in l 16 -> St ready (w_link busy [(48, Mint64, is l)] l [(0, Mint64, is b)]) m -> Dj (map fst (w_link busy [] l [])) ->
      Post ge K (fun v m' => v = l /\ St ready (w_link busy [] l []) m') (Callstate (Internal f_ngx_alloc_chain_link) [pl] K m).
    Proof.
      intros CK Fln HS D. pose proof (al_ready_store _ _ _ _ A) as Rs. destruct Ft as [Fr Fc Fl Fx Fb Fh Fv Fw Fp].
      apply p_entry. intros e le m1 En. inv En.
      match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end. rename m1 into m.
      match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [f_ngx_alloc_chain_link fn_params bind_parameter_temps] in H; injection H as H end.
      assert (Hp : le ! _pool = Some pl) by (subst le; reflexivity). match goal with H : _ = le |- _ => clear H end.
      repeat match goal with H : list_norepet _ |- _ => clear H | H : list_disjoint _ _ |- _ => clear H end.
      cbn [fn_body f_ngx_alloc_chain_link]. set (F := f_ngx_alloc_chain_link). unfold w_link, ws0 in HS. simp HS.
      seqs. rdi 10%nat. seqs. apply p_if. intros vt bz Ev Bv. eapply temp_val in Ev; [|eassumption]. subst vt.
      rewrite (proj2 (ptr_true _ _ _ _ Bv) (fits_0 _ _ Fln ltac:(lia))). seqs. any. seqs. wr D Rs 10%nat. seqs.
      apply p_return. intros vx vy Ev C. eapply temp_val in Ev; [|eassumption]. subst vx. apply cast_ptr in C. subst vy. cbn [call_cont]. rewrite (is_call_same K CK). apply p_ret.
      split; [reflexivity|]. eapply st_weak; [exact HS|]. unfold w_link, ws0, c_head, c_buf, c_rest, c_facts, c_old. cbn [app].
      do 12 (apply Forall_cons; [eexists; split; [cbn [fst]; find|cbn [snd]; intros x Ix; cbn [In] in Ix |- *; tauto]|]).
      apply Forall_forall. intros x Ix. exists (snd x). split; [|apply incl_refl]. rewrite <- surjective_pairing. cbn [In]. do 12 right. exact Ix.
    Qed.

    Lemma pick_large : Dj (map fst (ws0 (nx all) (exl [] [] all))) -> seen all [] -> n_cb n <> b -> fits_in (n_cb n) 0 -> Tail T -> Picks (exl [] [] all) (nx all).
    Proof.
      intros D Sn Ncb Fcb Tl le m k Hr Hc Hrev Hhc Hb HS K Ks H. pose proof (al_ready_store _ _ _ _ A) as Rs. destruct Ft as [Fr Fc Fl Fx Fb Fh Fv Fw Fp]. pose proof HS as HS0. unfold ws0 in HS. simp HS.
      unfold s_pick. set (F := f_ngx_http_set_keepalive).
      seqs. rdi 4%nat. seqs. rdi 4%nat. seqs. apply p_if. intros vt bz Ev Bv. eapply lt_test in Ev; [|eassumption|eassumption|exact Bv]. rewrite Lt in Ev. subst bz. clear vt Bv.
      seqs. rdi 0%nat. seqs. apply p_if. intros vt bz Ev Bv. eapply ne_test in Ev; [|eassumption|eassumption|exact (fits_0 _ _ Fb ltac:(lia))|exact Fcb|exact Bv].
      destruct Ev as [_ Eb]. rewrite (Eb (fun E0 => Ncb (eq_sym E0))). clear Eb Bv vt. fold s_link. unfold s_link.
      match goal with |- Post _ _ _ (State _ (Ssequence (Ssequence ?a ?x) ?y) _ _ _ _) => change x with s_while; set (rest := y) end.
      apply p_seq, p_seq. rdi 6%nat. apply p_skip. unfold F. clear HS.
      eapply (loop_runs (nx all) (Kseq rest k) K) with (ls1 := []) (ls2 := all) (Lp := []); try eassumption; [cbn [ksize]; lia| |reflexivity].
      repeat match goal with X : _ ! _ = Some _ |- _ => clear X end. clear HS0. intros l0 m1 l Hr Hc Hrev Hhc Hb Il HS. fold F.
      destruct (after_loop _ _ _ _ Il D HS) as [HS1 D1]. clear HS. destruct (Hall _ Il) as [Fln _]. cbn [fst] in Fln.
      apply p_skip. subst rest. pose proof HS1 as HS. unfold w_link, ws0 in HS. simp HS.
      seqs. rdi 0%nat. seqs. apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
      pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (ce_chain _ _ _ _ _ _ _ Ce) Ef Ff) as ->. clear Ef Ff vf HS.
      eapply args1 in Ea; [|eassumption]. subst args. apply p_use; [size|]. intros v1 m2 R. eapply chain_runs in R; [|exact I|exact Fln|exact HS1|exact D1].
      destruct R as [-> HS]. clear HS1. unfold w_link, ws0 in HS. simp HS. cbn [set_opttemp]. know. seqs.
      apply p_set. intros v2 Ev. eapply temp_val in Ev; [|eassumption]. subst v2. know. seqs.
      apply p_if. intros vt bz2 Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. destruct Ev as [_ Tp].
      destruct l as [| | | | |bl ol']; try contradiction. rewrite (Tp _ _ eq_refl). clear Tp Bv vt.
      seqs. wrn D1 Rs 11%nat (is b). { intros ? ? Ev C. eapply st_temp; eassumption. }
      seqs. wr D1 Rs 11%nat. seqs. wrn D1 Rs 6%nat (is (Vptr bl ol')). { intros ? ? Ev C. eapply st_temp; eassumption. }
      seqs. wr D1 Rs 6%nat.
      eapply (H (Vptr bl ol') ((rg pl 80, []) :: (rg (Vptr bl ol') 16, [(0, Mint64, is b)]) :: T)); try eassumption.
      - right. eexists. split; [exact Fln|]. split; [right; left; reflexivity|left; reflexivity].
      - destruct Tl as [Tl|[Fq' Iq]]; [left; exact Tl|right; split; [exact Fq'|do 2 right; exact Iq]].
    Qed.
  End Large.
End Keep.
