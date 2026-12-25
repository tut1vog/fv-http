(** * The body paths run (IV243, IV247, IV248)

    In the program of [InitWit] there are four more requests:

    - [w_req3] has [Content-Length: 3], and its buffer holds the bytes
      [SpecJoinWit.w_mem]: the request before it, its own head (both
      consumed), the body [abc] and [GET /]:
      [ngx_http_discard_request_body] and then [ngx_http_set_keepalive]
      return, [ngx_http_close_connection] not called, and the next request
      reads [GET /] ([kept_run]), in the same buffer, whole ([buf_run]);
    - [w_req4], [w_req5], [w_req6]: the body was read into a buffer of its
      own, with [GET /] or [GET /abc] behind it.  The bytes go into
      [r->header_in], which has room; into the first buffer of [hc->free];
      into a new buffer ([copied_runs]).

    So the premises of [BodyModel.kept_model] and [BodyModel.copied_model]
    can be met, by a body that is not empty and on each path of the copy.
    [memcpy] is a loop over the bytes, which meets the contract [CopyFns]
    ([memcpy_ok]).

    A model program, not nginx. *)

From Stdlib Require Import String List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem ClightExec InitRun CreateRun Cells KeepRun Handoff Walk BodyRun CopyRun BodyEnd BodyModel NextBuf InitWit HandWit.
From NginxFV Require SpecJoinWit.
Import ListNotations.
Local Open Scope Z_scope.

(** ** [memcpy] *)

Definition fd_memcpy := Internal f_memcpy.

Section Memcpy.
  Variables (m0 : mem) (x y : region) (bd : block) (od : ptrofs) (bs : block) (os : ptrofs) (n : Z).
  Hypothesis Ox : w_own m0 x.
  Hypothesis Ap : apart x y.
  Hypothesis Hn : 0 <= n <= Int64.max_signed.
  Hypothesis Hd : Ptrofs.unsigned od + n <= Ptrofs.max_unsigned.
  Hypothesis Hs : Ptrofs.unsigned os + n <= Ptrofs.max_unsigned.
  Hypothesis Ind : forall i, 0 <= i < n -> inr x bd (Ptrofs.unsigned od + i).
  Hypothesis Ins : forall i, 0 <= i < n -> inr y bs (Ptrofs.unsigned os + i).

  (** The first [j] bytes are copied, and nothing outside the target has
      changed. *)
  Definition Upto (j : Z) (m : mem) : Prop :=
    (forall z, w_own m0 z -> w_own m z) /\ Mem.unchanged_on (fun b z => ~ inr (bd, Ptrofs.unsigned od, n) b z) m0 m /\
    forall i z, 0 <= i < j -> Mem.load Mint8unsigned m0 bs (Ptrofs.unsigned os + i) = Some z -> Mem.load Mint8unsigned m bd (Ptrofs.unsigned od + i) = Some z.

  Lemma src_same m j : Upto j m -> forall i z, 0 <= i < n -> Mem.load Mint8unsigned m0 bs (Ptrofs.unsigned os + i) = Some z -> Mem.load Mint8unsigned m bs (Ptrofs.unsigned os + i) = Some z.
  Proof.
    intros (_ & Un & _) i z Hi L. eapply Mem.load_unchanged_on; [exact Un| |exact L]. intros q Hq [E Hz]. cbn in Hq. assert (q = Ptrofs.unsigned os + i) as -> by lia.
    apply (Ap bs (Ptrofs.unsigned os + i)); [|exact (Ins i Hi)]. subst bs. pose proof (Ind (Ptrofs.unsigned os + i - Ptrofs.unsigned od) ltac:(lia)) as X.
    replace (Ptrofs.unsigned od + (Ptrofs.unsigned os + i - Ptrofs.unsigned od)) with (Ptrofs.unsigned os + i) in X by lia. exact X.
  Qed.

  Lemma upto_store m j v z m' : Upto j m -> 0 <= j < n -> Mem.store Mint8unsigned m bd (Ptrofs.unsigned od + j) v = Some m' ->
    Mem.load Mint8unsigned m bs (Ptrofs.unsigned os + j) = Some z -> Val.load_result Mint8unsigned v = z -> Upto (j + 1) m'.
  Proof.
    intros H Hj S L R. pose proof (src_same _ _ H) as Sr. destruct H as (O & Un & C). split; [|split].
    - intros w W. eapply own_store; [exact (O _ W)|exact (O _ Ox)| |exact S]. intros i Hi. cbn in Hi. replace i with (Ptrofs.unsigned od + j) by lia. apply Ind. lia.
    - eapply Mem.unchanged_on_trans; [exact Un|]. eapply Mem.store_unchanged_on; [exact S|]. intros i Hi N. apply N. cbn in Hi |- *. split; [reflexivity|lia].
    - intros i w Hi Lw. destruct (Z.eq_dec i j) as [->|N].
      + rewrite (Mem.load_store_same _ _ _ _ _ _ S), R. rewrite <- L. apply Sr; [lia|exact Lw].
      + rewrite (Mem.load_store_other _ _ _ _ _ _ S); [apply C; [lia|exact Lw]|]. right. cbn. lia.
  Qed.
End Memcpy.

Lemma ltu_test le m i n v bb : eval_expr wge empty_env le m (Ebinop Olt (Etempvar _w_n tulong) (Etempvar _w_len tulong) tint) v ->
  le ! _w_n = Some (Vlong (Int64.repr i)) -> le ! _w_len = Some (Vlong (Int64.repr n)) -> 0 <= i <= Int64.max_signed -> 0 <= n <= Int64.max_signed ->
  bool_val v tint m = Some bb -> bb = if zlt i n then true else false.
Proof.
  intros H X Y Hi Hn B. noev H. repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [tval H X|tval H Y] end.
  match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename H into S end. cbn [typeof] in S.
  change (Some (Val.of_bool (Int64.ltu (Int64.repr i) (Int64.repr n))) = Some v) in S. injection S as <-. rewrite ltu64 in B by assumption. exact (of_bool_if _ _ _ B).
Qed.

(** [p + i] for a [void *] temporary [p]. *)
Lemma at_lval le m p b o i b1 o1 bf : eval_lvalue wge empty_env le m (e_at p) b1 o1 bf -> le ! p = Some (Vptr b o) -> le ! _w_n = Some (Vlong (Int64.repr i)) ->
  0 <= i <= Int64.max_signed -> Ptrofs.unsigned o + i <= Ptrofs.max_unsigned -> b1 = b /\ Ptrofs.unsigned o1 = Ptrofs.unsigned o + i /\ bf = Full.
Proof.
  intros H X N Hi Hm. unfold e_at in H. inv H. match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => noev H end.
  match goal with H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => noev H end. repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => first [tval H X|tval H N] end.
  match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in H; apply cast_ptr in H; subst end.
  match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn [typeof] in H; rewrite sem_padd in H; injection H as <- <- end.
  split; [reflexivity|]. split; [|reflexivity]. change Int64.max_signed with 9223372036854775807 in Hi. pose proof (Ptrofs.unsigned_range o). rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  unfold Ptrofs.add, Ptrofs.of_int64. rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite (Ptrofs.unsigned_repr i) by (change Ptrofs.max_unsigned with 18446744073709551615; lia). apply Ptrofs.unsigned_repr. lia.
Qed.

Lemma memcpy_ok m x y bd od bs os n v m' : w_own m x -> w_own m y -> apart x y -> 0 <= n <= Int64.max_signed ->
  Ptrofs.unsigned od + n <= Ptrofs.max_unsigned -> Ptrofs.unsigned os + n <= Ptrofs.max_unsigned ->
  (forall i, 0 <= i < n -> inr x bd (Ptrofs.unsigned od + i)) -> (forall i, 0 <= i < n -> inr y bs (Ptrofs.unsigned os + i)) ->
  returns wge fd_memcpy [Vptr bd od; Vptr bs os; Vlong (Int64.repr n)] m v m' ->
  Frame w_own nowhere [(bd, Ptrofs.unsigned od, n)] m m' /\
  forall i z, 0 <= i < n -> Mem.load Mint8unsigned m bs (Ptrofs.unsigned os + i) = Some z -> Mem.load Mint8unsigned m' bd (Ptrofs.unsigned od + i) = Some z.
Proof.
  intros Ox Oy Ap Hn Hd Hs Ind Ins (K & CK & R).
  assert (P : Upto m bd od bs os n n m').
  { revert v m' R. apply (posted wge K (fun _ m' => Upto m bd od bs os n n m') (Callstate fd_memcpy [Vptr bd od; Vptr bs os; Vlong (Int64.repr n)] K m)). intros TR.
    ent f_memcpy. rename m1 into m2.
    assert (Ld : le ! _w_d = Some (Vptr bd od)) by (subst le; reflexivity). assert (Ls : le ! _w_s = Some (Vptr bs os)) by (subst le; reflexivity).
    assert (Ll : le ! _w_len = Some (Vlong (Int64.repr n))) by (subst le; reflexivity). ent2.
    cbn [fn_body f_memcpy]. seqs. calc (Vlong (Int64.repr 0)). seqs.
    assert (I0 : Upto m2 bd od bs os n 0 m2) by (split; [auto|split; [apply Mem.unchanged_on_refl|intros; lia]]).
    pose (j := 0). change (Upto m2 bd od bs os n j m2) in I0. assert (Hj : 0 <= j <= n) by (subst j; lia).
    match goal with H : _ ! _w_n = Some _ |- _ => change (Int64.repr 0) with (Int64.repr j) in H; rename H into Lj end. clearbody j.
    assert (F : exists f, (Z.to_nat (n - j) < f)%nat) by eauto. destruct F as [f F].
    assert (Goal : forall f j le1 m1, (Z.to_nat (n - j) < f)%nat -> 0 <= j <= n -> Upto m2 bd od bs os n j m1 -> le1 ! _w_d = Some (Vptr bd od) -> le1 ! _w_s = Some (Vptr bs os) ->
      le1 ! _w_len = Some (Vlong (Int64.repr n)) -> le1 ! _w_n = Some (Vlong (Int64.repr j)) ->
      Post wge K (fun _ m' => Upto m2 bd od bs os n n m') (State f_memcpy (Swhile (Ebinop Olt (Etempvar _w_n tulong) (Etempvar _w_len tulong) tint)
        (Ssequence (Sset _w_x (e_at _w_s)) (Ssequence (Sassign (e_at _w_d) (Etempvar _w_x tuchar)) (Sset _w_n (Ebinop Oadd (Etempvar _w_n tulong) (Econst_long Int64.one tulong) tulong)))))
        (Kseq (Sreturn (Some (Etempvar _w_d (tptr tvoid)))) K) empty_env le1 m1)).
    2: { eapply Goal; eassumption. }
    clear - Ox Ap Hn Hd Hs Ind Ins CK. induction f as [|f IH]; intros j le m1 F Hj Up Ld Ls Ll Lj; [lia|].
    apply p_while. intros v bb Ev Bv. eapply ltu_test in Ev; [|exact Lj|exact Ll|lia|exact Hn|exact Bv]. clear Bv v. subst bb. destruct (zlt j n) as [L|L].
    2: { assert (j = n) as -> by lia. seqs. apply p_return. intros v2 v _ _. cbn [call_cont]. rewrite (is_call_same K CK). apply p_ret. exact Up. }
    seqs. apply p_set. intros z Ez.
    assert (Lz : Mem.load Mint8unsigned m1 bs (Ptrofs.unsigned os + j) = Some z).
    { inv Ez. match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => eapply at_lval in H; [|exact Ls|exact Lj|lia|lia]; destruct H as (-> & Eo & ->) end.
      match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; match goal with H : access_mode _ = _ |- _ => cbn in H; try discriminate H end end.
      match goal with H : By_value _ = By_value _ |- _ => injection H as <- end. match goal with H : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in H; destruct (zle _ _); [|discriminate H]; rewrite Eo in H; exact H end. }
    clear Ez. know. seqs. apply p_assign. intros b o bf v2 v m3 El Ev C As.
    eapply at_lval in El; [|eassumption|eassumption|lia|lia]. destruct El as (-> & Eo & ->). eapply temp_val in Ev; [|eassumption]. subst v2.
    inv As; match goal with H : access_mode _ = _ |- _ => cbn in H; try discriminate H end. match goal with H : By_value _ = By_value _ |- _ => injection H as <- end.
    match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => rename H into St end. unfold Mem.storev in St. destruct (zle _ _); [|discriminate St]. rewrite Eo in St.
    assert (Lr : Val.load_result Mint8unsigned v = z).
    { pose proof (Mem.load_cast _ _ _ _ _ Lz) as Zx. cbn in Zx. cbn [typeof e_at] in C. destruct z as [|k| | | |]; cbn in C; try discriminate C.
      injection C as <-. cbn in Zx |- *. injection Zx as Zx. rewrite <- !Zx. rewrite ?Int.zero_ext_idem by lia. reflexivity. }
    pose proof (upto_store _ _ _ _ _ _ _ _ Ox Ap Ind Ins _ _ _ _ _ Up ltac:(lia) St Lz Lr) as Up'.
    apply p_skip. apply p_set. intros v3 Ev3.
    assert (v3 = Vlong (Int64.repr (j + 1))) as ->.
    { assert (E3 : v3 = Vlong (Int64.add (Int64.repr j) Int64.one)) by (eapply expr_det; [exact Ev3|ev; reflexivity]). rewrite E3. f_equal.
      change Int64.max_signed with 9223372036854775807 in Hn. unfold Int64.add. change (Int64.unsigned Int64.one) with 1. rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). reflexivity. }
    clear Ev3. know. apply p_again; [left; reflexivity|]. apply (IH (j + 1)); try eassumption; lia. }
  destruct P as (O & Un & C). split; [|exact C]. intros r Or _. split; [exact (O _ Or)|].
  eapply Mem.unchanged_on_implies; [exact Un|]. intros b z [_ N] _ X. exact (Forall_inv N X).
Qed.

Lemma wit_bodyfns : BodyFns wge w_own fd_timer.
Proof. eapply body_fns; [exact wit_callees|..]; match goal with |- fn_at _ ?i _ => exists (blk i) end; split; vm_compute; reflexivity. Qed.
Lemma wit_copyfns : CopyFns wge w_own fd_memcpy.
Proof.
  split; [| | |exact memcpy_ok]; match goal with |- fn_at _ ?i _ => exists (blk i) end; split; vm_compute; reflexivity.
Qed.

(** ** The first call of each run *)

Definition after_ (r : option (val * amem)) : amem := match r with Some (_, a) => a | None => mkA [] [] [] end.
Definition ok_ (r : option (val * amem)) : bool := match r with Some (Vlong i, _) => Int64.eq i Int64.zero | _ => false end.
Definition run_body := run wge 400 f_ngx_http_discard_request_body [at_blk _w_req3] amem0.
Definition run_copy (r b : ident) := run wge 400 f_ngx_http_copy_pipelined_header [at_blk r; at_blk b] amem0.

Lemma first_run f args : ok_ (run wge 400 f args amem0) = true -> forall m, Genv.init_mem wprog = Some m ->
  exists m', Rep m' (after_ (run wge 400 f args amem0)) /\ returns wge (Internal f) args m (Vlong Int64.zero) m'.
Proof.
  intros G m M. destruct (run wge 400 f args amem0) as [[v a]|] eqn:R; [|discriminate G]. destruct v; try discriminate G. cbn in G.
  pose proof (Int64.eq_spec i Int64.zero) as Q. rewrite G in Q. subst i. exact (run_returns _ _ _ _ _ _ _ _ (init_rep _ M) R).
Qed.
Lemma body_ok : ok_ run_body = true. Proof. vm_compute. reflexivity. Qed.
Lemma copy_ok1 : ok_ (run_copy _w_req4 _w_rb1) = true. Proof. vm_compute. reflexivity. Qed.
Lemma copy_ok2 : ok_ (run_copy _w_req5 _w_rb2) = true. Proof. vm_compute. reflexivity. Qed.
Lemma copy_ok3 : ok_ (run_copy _w_req6 _w_rb2) = true. Proof. vm_compute. reflexivity. Qed.

(** ** From the first call to the next request *)

(** Facts of a memory that is known by [a]. *)
Lemma rep_used m a k : Rep m a -> 0 <= k <= 8 -> aload a Mint64 bused 0 = Some (Vlong (Int64.repr k)) -> existsb (covers bslots (4096 * k) 32768) (zones a) = true -> Used m k.
Proof.
  intros R Hk L Z0. split; [exact Hk|]. split; [exact (aload_sound _ _ _ _ _ _ R L)|]. intros i Hi. apply byte_zero.
  apply existsb_exists in Z0 as ([[b lo] hi] & I & C). apply covers_sound in C as (-> & C1 & C2). pose proof (rep_z _ _ R) as F. rewrite Forall_forall in F. specialize (F _ I). cbn in F.
  apply F; [lia|cbn; lia|apply Z.divide_1_l].
Qed.

(** One cell: the region is a variable, or slots that are handed out. *)
Ltac facts_r R := cbn [snd fst];
  repeat (apply Forall_cons; [split; [lia|]; split; [cbn; lia|];
    first [eexists; split; [apply (aload_sound _ _ _ _ _ _ R); vm_compute; reflexivity|reflexivity]
          |exists (Vint Int.zero); split; [apply (aload_sound _ _ _ _ _ _ R); vm_compute; reflexivity|exists Int.zero; split; [reflexivity|repeat constructor; try lia; apply Int.bits_zero]]]|]); apply Forall_nil.
Ltac own_r Us := split; [discriminate|]; first [discriminate|intros _; eexists; split; [exact Us|vm_compute; discriminate]].
Ltac cell_r R Us := split; [cbn [fst]; own_r Us|facts_r R].
Ltac cells_r R Us := repeat (apply Forall_cons; [cell_r R Us|]); apply Forall_nil.

Lemma goes_ n m a w k : Rep m a -> open_ (run wge 400 f_ngx_http_set_keepalive [n_r n] a) = Some (Vlong Int64.zero) -> KeepEntry wge w_ready w_own m (n_r n) (n_c n) (n_rev n) w k ->
  exists l v m', execution wge (Internal f_ngx_http_set_keepalive) [n_r n] m l v m' /\ ~ Closes wge fd_close (n_c n) l m' /\ NextEntry wge m' (n_rev n) (skipn k w) SI.new_request.
Proof.
  intros R0 G KE. destruct (run _ _ _ _ _) as [[v a']|] eqn:R; [|discriminate G]. cbn [open_] in G.
  destruct (run_returns _ _ _ _ _ _ _ _ R0 R) as (m' & R' & Rt). apply returns_execution in Rt. destruct Rt as [l Rt].
  assert (N : ~ Closes wge fd_close (n_c n) l m').
  { intros (K1 & m1 & v1 & CK & C). apply ran_ret in C. pose proof (close_marks _ _ _ _ (ex_intro _ K1 (conj CK C))) as C'. pose proof (aload_sound _ _ _ _ _ _ R' G) as Z0. rewrite C' in Z0. discriminate Z0. }
  exists l, v, m'. split; [exact Rt|]. split; [exact N|].
  destruct (keep_handoff _ _ _ _ _ _ _ _ _ slot_alloc _ _ _ _ _ _ _ _ _ wit_unit wit_callees KE Rt) as [C|X]; [destruct (N C)|exact X].
Qed.
Lemma goes n m a w k : Rep m a -> open_ (run wge 400 f_ngx_http_set_keepalive [n_r n] a) = Some (Vlong Int64.zero) -> KeepEntry wge w_ready w_own m (n_r n) (n_c n) (n_rev n) w k ->
  Hands wge fd_create fd_palloc fd_pcalloc fd_close slot_alloc m (n_r n) (SH.mkHand w k (skipn k w) SI.new_request).
Proof. intros R0 G KE. destruct (goes_ _ _ _ _ _ R0 G KE) as (l & v & m' & X). exists (n_c n), (n_rev n), l, v, m'. split; [exact KE|exact X]. Qed.

(** *** A body of three bytes in the buffer *)

Definition the_body : Body := Eval vm_compute in
  mkBody (at_blk _w_req3) (at_blk _w_conn2) (at_blk _w_rev2) (at_blk _w_wev) (at_blk _w_buf2) (blk _w_bytes2) Ptrofs.zero (Ptrofs.repr 79) (map Int.repr body_w).
Definition n_body : Names := Eval vm_compute in
  mkNames (at_blk _w_req3) (at_blk _w_conn2) the_log the_lctx (at_blk _w_buf2) (at_blk _w_buf2) (at_blk _w_hc) (at_blk _w_rev2) (at_blk _w_wev) (at_blk _ngx_posted_events) (at_blk _w_pool) (blk _ngx_posted_events)
    [(32, Mint64, is (Vptr (blk _w_bytes2) Ptrofs.zero)); (40, Mint64, is (Vptr (blk _w_bytes2) (Ptrofs.repr 128)))].

Lemma body_entry m : Genv.init_mem wprog = Some m -> BodyEntry w_own m (at_blk _w_req3) body_w 71 3.
Proof.
  intros M. pose proof (init_rep _ M) as R. assert (Us : Used m 0) by (apply (rep_used _ _ _ R); [lia|vm_compute; reflexivity|vm_compute; reflexivity]).
  split; [|split; [vm_compute; discriminate|cbn; split; [lia|vm_compute; discriminate]]|repeat constructor; lia].
  exists the_body, (Ptrofs.repr 71). split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [split; fits_|]. split; [reflexivity|]. split; [reflexivity|].
  split; [unfold cells, y_req; dj_|]. unfold cells, y_req. cbn [the_body y_r y_c y_rev y_wev y_b y_bb y_os y_ol y_w map body_w bytes_from]. cells_r R Us.
Qed.

Ltac keep_ R Us n bb os p l busy ex T := split; [|cbn; lia|repeat constructor; lia];
  exists n, bb, os, p, l, busy, ex, T; do 3 (split; [reflexivity|]);
  split; [split; fits_|]; split; [vm_compute; reflexivity|]; split; [reflexivity|]; split; [reflexivity|].

Lemma keep_body m : Rep m (after_ run_body) -> KeepBuf wge w_ready w_own m (n_r n_body) (n_c n_body) (n_rev n_body) body_w 74 128.
Proof.
  intros R. assert (Us : Used m 0) by (apply (rep_used _ _ _ R); [lia|vm_compute; reflexivity|vm_compute; reflexivity]).
  split; [|cbn; lia|cbn; lia|repeat constructor; lia].
  exists n_body, (y_bb the_body), Ptrofs.zero, (Ptrofs.repr 74), (Ptrofs.repr 79), (Ptrofs.repr 128), (@nil cell). do 3 (split; [reflexivity|]).
  split; [split; fits_|]. split; [vm_compute; reflexivity|]. do 5 (split; [reflexivity|]). split; [left; reflexivity|]. split; [dj_|]. split; [exists 0; exact Us|].
  cbn [ws0 c_head c_old c_buf c_rest c_facts app map body_w bytes_from n_bx n_body]. cells_r R Us.
Qed.
Lemma run_keep_body : open_ (run wge 400 f_ngx_http_set_keepalive [n_r n_body] (after_ run_body)) = Some (Vlong Int64.zero).
Proof. vm_compute. reflexivity. Qed.

(** The run of the two calls: the state after the header, and what the next
    request reads.  The body [abc] is not among it. *)
Theorem kept_run : KeptRun wge SpecJoinWit.w_kept.
Proof.
  destruct init_exists as [m M]. destruct (first_run _ _ body_ok _ M) as (m1 & R1 & Rt).
  exists fd_create, fd_palloc, fd_pcalloc, fd_destroy, fd_free, fd_rdev, fd_timer, fd_close, slot_alloc, m, (at_blk _w_req3), (Vlong Int64.zero), m1, m1.
  split; [exact wit_unit|]. split; [exact wit_callees|]. split; [exact wit_bodyfns|]. split; [exact (body_entry _ M)|]. split; [exact Rt|]. split; [apply Mem.unchanged_on_refl|].
  exact (goes n_body _ _ _ _ R1 run_keep_body (keep_buf_entry _ _ _ _ _ _ _ _ _ _ (keep_body _ R1))).
Qed.

(** The same call of keepalive, with the whole buffer. *)
Theorem buf_run : BufRun wge SpecJoinWit.w_next.
Proof.
  destruct init_exists as [m M]. destruct (first_run _ _ body_ok _ M) as (m1 & R1 & _). pose proof (keep_body _ R1) as KB.
  destruct (goes_ n_body _ _ _ _ R1 run_keep_body (keep_buf_entry _ _ _ _ _ _ _ _ _ _ KB)) as (l & v & m' & X).
  exists fd_create, fd_palloc, fd_pcalloc, fd_destroy, fd_free, fd_rdev, fd_timer, fd_close, slot_alloc, m1, (n_r n_body), (n_c n_body), (n_rev n_body), l, v, m'.
  split; [exact wit_unit|]. split; [exact wit_callees|]. split; [exact KB|exact X].
Qed.

(** *** The three paths of the copy *)

Definition bin := Eval vm_compute in blk _w_bytes3.
Definition brb1 := Eval vm_compute in blk _w_rbytes1.
Definition brb2 := Eval vm_compute in blk _w_rbytes2.
Definition bfree := Eval vm_compute in blk _w_fbytes.
Definition r4 := Eval vm_compute in at_blk _w_req4.
Definition r5 := Eval vm_compute in at_blk _w_req5.
Definition r6 := Eval vm_compute in at_blk _w_req6.
Definition v_rb1 := Eval vm_compute in at_blk _w_rb1.
Definition v_rb2 := Eval vm_compute in at_blk _w_rb2.
Definition v_buf3 := Eval vm_compute in at_blk _w_buf3.
Definition v_fbuf := Eval vm_compute in at_blk _w_fbuf.
Definition v_flink := Eval vm_compute in at_blk _w_flink.
Definition v_hc := Eval vm_compute in at_blk _w_hc.
Definition v_hc3 := Eval vm_compute in at_blk _w_hc3.
Definition v_conn3 := Eval vm_compute in at_blk _w_conn3.
Definition v_conf2 := Eval vm_compute in at_blk _w_conf2.
Definition bconfs2 := Eval vm_compute in blk _w_confs2.
Definition bpool := Eval vm_compute in blk _w_pool.
Definition bcore := Eval vm_compute in blk _ngx_http_core_module.

Definition hand1 : SH.handoff := SH.mkHand ([13; 10] ++ rest1) 2 rest1 SI.new_request.
Definition hand2 : SH.handoff := SH.mkHand rest2 0 rest2 SI.new_request.

Lemma start_used m : Genv.init_mem wprog = Some m -> Used m 0.
Proof. intros M. apply (rep_used _ _ _ (init_rep _ M)); [lia|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

Ltac side := lazymatch goal with
  | |- fits_in _ _ => fits_
  | |- _ = _ => first [reflexivity|vm_compute; reflexivity]
  | |- _ <= _ <= _ => split; [cbn; lia|vm_compute; discriminate]
  | |- _ < _ <= _ => split; [cbn; lia|vm_compute; discriminate]
  | |- _ <= _ < _ => split; [cbn; lia|cbn; lia]
  end.

(** There is room in [r->header_in]. *)
Lemma entry_room m : Genv.init_mem wprog = Some m -> CopyEntry wge fd_create fd_palloc fd_pcalloc slot_alloc m r4 v_rb1 [] rest1.
Proof.
  intros M. pose proof (init_rep _ M) as R. pose proof (start_used _ M) as Us.
  apply (CE_room wge fd_create fd_palloc fd_pcalloc slot_alloc m r4 v_rb1 [] rest1 brb1 (Ptrofs.repr 3) (Ptrofs.repr 8) v_buf3 bin (Ptrofs.repr 2) (Ptrofs.repr 2) (Ptrofs.repr 8) 6 []); try side.
  - dj_.
  - split; [exact Logic.I|]. cbn [rest1 map bytes_from app]. cells_r R Us.
Qed.

(** There is not, and [hc->free] has a buffer. *)
Lemma entry_free m : Genv.init_mem wprog = Some m -> CopyEntry wge fd_create fd_palloc fd_pcalloc slot_alloc m r5 v_rb2 [] rest2.
Proof.
  intros M. pose proof (init_rep _ M) as R. pose proof (start_used _ M) as Us.
  apply (CE_free wge fd_create fd_palloc fd_pcalloc slot_alloc m r5 v_rb2 [] rest2 brb2 (Ptrofs.repr 3) (Ptrofs.repr 11) v_buf3 bin (Ptrofs.repr 2) (Ptrofs.repr 8) 6
    v_fbuf bfree Ptrofs.zero (Ptrofs.repr 16) 16 v_hc3 v_flink []); try side.
  - dj_.
  - split; [exact Logic.I|]. cbn [rest2 map bytes_from app]. cells_r R Us.
  - facts_r R.
Qed.

(** [hc->free] is empty too: a new buffer of
    [large_client_header_buffers.size] bytes. *)
Lemma entry_new m : Genv.init_mem wprog = Some m -> CopyEntry wge fd_create fd_palloc fd_pcalloc slot_alloc m r6 v_rb2 [] rest2.
Proof.
  intros M. pose proof (init_rep _ M) as R. pose proof (start_used _ M) as Us.
  apply (CE_new wge fd_create fd_palloc fd_pcalloc slot_alloc m r6 v_rb2 [] rest2 brb2 (Ptrofs.repr 3) (Ptrofs.repr 11) v_buf3 bin (Ptrofs.repr 2) (Ptrofs.repr 8) 6
    v_hc v_conn3 bpool Ptrofs.zero bconfs2 Ptrofs.zero bcore Int64.zero v_conf2 16 []); try side.
  - cbn [conf_cells app]. dj_.
  - split; [exists 0; exact Us|]. cbn [conf_cells rest2 map bytes_from app]. cells_r R Us.
  - facts_r R.
Qed.

Definition n_room : Names := Eval vm_compute in
  mkNames r4 v_conn3 the_log the_lctx v_buf3 v_buf3 v_hc (at_blk _w_rev3) (at_blk _w_wev) (at_blk _ngx_posted_events) (at_blk _w_pool) (blk _ngx_posted_events) [].
Definition n_free : Names := Eval vm_compute in
  mkNames r5 v_conn3 the_log the_lctx v_fbuf v_buf3 v_hc3 (at_blk _w_rev3) (at_blk _w_wev) (at_blk _ngx_posted_events) (at_blk _w_pool) (blk _ngx_posted_events) [].
(** The allocator's slots: the buffer, its memory, the link. *)
Definition slot (i : Z) : val := Vptr bslots (Ptrofs.repr (4096 * i)).
Definition n_new : Names := Eval vm_compute in
  mkNames r6 v_conn3 the_log the_lctx (slot 0) v_buf3 v_hc (at_blk _w_rev3) (at_blk _w_wev) (at_blk _ngx_posted_events) (at_blk _w_pool) (blk _ngx_posted_events) [].
Definition free_chain : list (val * val) := Eval vm_compute in [(v_flink, v_fbuf)].
Definition new_chain : list (val * val) := Eval vm_compute in [(slot 2, slot 0)].
Definition run1 := run_copy _w_req4 _w_rb1.
Definition run2 := run_copy _w_req5 _w_rb2.
Definition run3 := run_copy _w_req6 _w_rb2.

Lemma keep_room m : Rep m (after_ run1) -> KeepEntry wge w_ready w_own m (n_r n_room) (n_c n_room) (n_rev n_room) ([13; 10] ++ rest1) 2.
Proof.
  intros R. assert (Us : Used m 0) by (apply (rep_used _ _ _ R); [lia|vm_compute; reflexivity|vm_compute; reflexivity]).
  keep_ R Us n_room bin Ptrofs.zero (Ptrofs.repr 2) (Ptrofs.repr 7) Vnullptr (@nil cell) (@nil cell).
  split; [apply P_own; reflexivity|]. split; [left; reflexivity|]. split; [dj_|]. split; [exists 0; exact Us|].
  cbn [ws0 c_head c_old c_buf c_rest c_facts app map rest1 bytes_from]. cells_r R Us.
Qed.

Ltac large n ch := apply P_large;
  [intros p [<-|[]]; split; [fits_|left; reflexivity]
  |apply (S_no n ch ch [] (fst (nth 0 ch (Vundef, Vundef))) []); [vm_compute; reflexivity|intros p []]
  |discriminate|fits_].
Lemma keep_free m : Rep m (after_ run2) -> KeepEntry wge w_ready w_own m (n_r n_free) (n_c n_free) (n_rev n_free) rest2 0.
Proof.
  intros R. assert (Us : Used m 0) by (apply (rep_used _ _ _ R); [lia|vm_compute; reflexivity|vm_compute; reflexivity]).
  keep_ R Us n_free bfree Ptrofs.zero Ptrofs.zero (Ptrofs.repr 8) (nx free_chain) (exl n_free [] [] [] free_chain) (@nil cell).
  split; [large n_free free_chain|]. split; [left; reflexivity|].
  split; [unfold Dj; cbn [ws0 c_head c_old c_buf c_rest c_facts app map fst snd exl todo vis nx free_chain rest2]; dj_|]. split; [exists 0; exact Us|].
  cbn [ws0 c_head c_old c_buf c_rest c_facts app map rest2 bytes_from exl vis todo nx free_chain]. cells_r R Us.
Qed.
(** Regions of different blocks, or one behind the other. *)
Ltac apart_r := first [apart_|let b := fresh in let z := fresh in let X := fresh in let Y := fresh in intros b z [_ X] [_ Y]; cbn [rg inr n_b n_new fits_in] in X, Y; replace (Ptrofs.unsigned (Ptrofs.repr 4096)) with 4096 in * by (vm_compute; reflexivity); cbn -[Z.add Z.le Z.lt] in X, Y; lia].
Lemma keep_new m : Rep m (after_ run3) -> KeepEntry wge w_ready w_own m (n_r n_new) (n_c n_new) (n_rev n_new) rest2 0.
Proof.
  intros R. assert (Us : Used m 3) by (apply (rep_used _ _ _ R); [lia|vm_compute; reflexivity|vm_compute; reflexivity]).
  keep_ R Us n_new bslots (Ptrofs.repr 4096) (Ptrofs.repr 4096) (Ptrofs.repr 4104) (nx new_chain) (exl n_new [] [] [] new_chain) (@nil cell).
  split; [large n_new new_chain|]. split; [left; reflexivity|].
  split; [unfold Dj; cbn [ws0 c_head c_old c_buf c_rest c_facts app map fst snd exl todo vis nx new_chain rest2];
    repeat (apply FOP_cons; [repeat (apply Forall_cons; [apart_r|]); apply Forall_nil|]); apply FOP_nil|]. split; [exists 3; exact Us|].
  cbn [ws0 c_head c_old c_buf c_rest c_facts app map rest2 bytes_from exl vis todo nx new_chain]. cells_r R Us.
Qed.

Lemma run_keep1 : open_ (run wge 400 f_ngx_http_set_keepalive [n_r n_room] (after_ run1)) = Some (Vlong Int64.zero).
Proof. vm_compute. reflexivity. Qed.
Lemma run_keep2 : open_ (run wge 400 f_ngx_http_set_keepalive [n_r n_free] (after_ run2)) = Some (Vlong Int64.zero).
Proof. vm_compute. reflexivity. Qed.
Lemma run_keep3 : open_ (run wge 400 f_ngx_http_set_keepalive [n_r n_new] (after_ run3)) = Some (Vlong Int64.zero).
Proof. vm_compute. reflexivity. Qed.

(** The bytes [u] behind the body, through each path. *)
Theorem copied_runs : CopiedRun wge (SE.mkCopied [] rest1 hand1) /\ CopiedRun wge (SE.mkCopied [] rest2 hand2) /\
  exists m m1, Genv.init_mem wprog = Some m /\ CopyEntry wge fd_create fd_palloc fd_pcalloc slot_alloc m r6 v_rb2 [] rest2 /\
    returns wge (Internal f_ngx_http_copy_pipelined_header) [r6; v_rb2] m (Vlong Int64.zero) m1 /\ Hands wge fd_create fd_palloc fd_pcalloc fd_close slot_alloc m1 r6 hand2.
Proof.
  destruct init_exists as [m M]. split; [|split].
  - destruct (first_run _ _ copy_ok1 _ M) as (m1 & R1 & Rt).
    exists fd_create, fd_palloc, fd_pcalloc, fd_destroy, fd_free, fd_rdev, fd_timer, fd_close, fd_memcpy, slot_alloc, m, r4, v_rb1, m1, m1.
    split; [exact wit_unit|]. split; [exact wit_callees|]. split; [exact wit_copyfns|]. split; [exact (entry_room _ M)|]. split; [repeat constructor; lia|]. split; [exact Rt|]. split; [apply Mem.unchanged_on_refl|].
    exact (goes n_room _ _ _ _ R1 run_keep1 (keep_room _ R1)).
  - destruct (first_run _ _ copy_ok2 _ M) as (m1 & R1 & Rt).
    exists fd_create, fd_palloc, fd_pcalloc, fd_destroy, fd_free, fd_rdev, fd_timer, fd_close, fd_memcpy, slot_alloc, m, r5, v_rb2, m1, m1.
    split; [exact wit_unit|]. split; [exact wit_callees|]. split; [exact wit_copyfns|]. split; [exact (entry_free _ M)|]. split; [repeat constructor; lia|]. split; [exact Rt|]. split; [apply Mem.unchanged_on_refl|].
    exact (goes n_free _ _ _ _ R1 run_keep2 (keep_free _ R1)).
  - destruct (first_run _ _ copy_ok3 _ M) as (m1 & R1 & Rt). exists m, m1. split; [exact M|]. split; [exact (entry_new _ M)|]. split; [exact Rt|].
    exact (goes n_new _ _ _ _ R1 run_keep3 (keep_new _ R1)).
Qed.
