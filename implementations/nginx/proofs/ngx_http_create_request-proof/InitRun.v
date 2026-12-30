(** * What every returning call of [ngx_http_alloc_request] leaves in the request (IV225-IV227)

    The two functions are the release's own text (extract.sh), with
    [ngx_list_init], which [ngx_http_alloc_request] calls.  The allocator is
    a premise ([ReqMem.Alloc]).

    - [Unit ge ...]: the global environment has this unit's structs, and the
      names the functions call are the functions given;
    - [list_runs]: [ngx_list_init] writes inside its list only;
    - [alloc_runs_identity]: the successful result also retains its connection,
      its self-reference as main request, and its pool (IV-O606 partial step);
    - [alloc_runs]: a call of [ngx_http_alloc_request] that returns gives
      NULL, or a new request in which the loads at the offsets of [init]
      are the initial values. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract RunTo ReqMem.
Import ListNotations.
Local Open Scope Z_scope.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation tconn := (Tstruct _ngx_connection_s noattr).
Notation tlog := (Tstruct _ngx_log_s noattr).
Definition cenv : composite_env := prog_comp_env prog.

Record Unit (ge : genv) (create palloc pcalloc destroy : fundef) : Prop := mkUnit {
  un_cenv : genv_cenv ge = cenv;
  un_create : exists b, Genv.find_symbol ge _ngx_create_pool = Some b /\ Genv.find_funct_ptr ge b = Some create;
  un_palloc : exists b, Genv.find_symbol ge _ngx_palloc = Some b /\ Genv.find_funct_ptr ge b = Some palloc;
  un_pcalloc : exists b, Genv.find_symbol ge _ngx_pcalloc = Some b /\ Genv.find_funct_ptr ge b = Some pcalloc;
  un_destroy : exists b, Genv.find_symbol ge _ngx_destroy_pool = Some b /\ Genv.find_funct_ptr ge b = Some destroy;
  un_list : exists b, Genv.find_symbol ge _ngx_list_init = Some b /\ Genv.find_funct_ptr ge b = Some (Internal f_ngx_list_init);
  un_alloc : exists b, Genv.find_symbol ge _ngx_http_alloc_request = Some b /\ Genv.find_funct_ptr ge b = Some (Internal f_ngx_http_alloc_request) }.

(** ** The initial values, by offset in [ngx_http_request_t] *)

Definition is (w : val) (v : val) : Prop := v = w.
Definition null_at (d : Z) : fact := (d, Mint64, is Vnullptr).
Fixpoint upto (n : nat) (d : Z) : list Z := match n with O => [] | S n => d :: upto n (d + 8) end.
(** Zero, and not written: the pointers of [headers_in], [server.len], the
    unit of [connection_type] and [chunked], [http_protocol.data], the unit
    of the four URI flags, that of [keepalive], [state], the parser's
    pointers, [http_minor] and [http_major]. *)
Definition zero_part : list fact :=
  map null_at (upto 26 168) ++ [null_at 408; (440, Mint32, bits0 [0; 1; 2]); null_at 952; (1140, Mint32, bits0 [21; 22; 23; 24]);
    (1148, Mint32, bits0 [1]); null_at 1160] ++ map null_at (upto 11 1248) ++ [(1336, Mint32, bits0 (map Z.of_nat (seq 0 32)))].
(** Written: [method], [http_version], [content_length_n], [keep_alive_n]. *)
Definition init : list fact :=
  [(432, Mint64, is (Vlong (Int64.repr (-1)))); (424, Mint64, is (Vlong (Int64.repr (-1))));
   (840, Mint64, is (Vlong (Int64.repr 1000))); (832, Mint64, is (Vlong (Int64.repr 1)))] ++ zero_part.

(** ** Where [r->header_in] comes from (IV236)

    [Src own m c Q]: the value that [ngx_http_alloc_request] stores in
    [r->header_in] satisfies [Q].  Either [Q] says nothing, or [c->data] is
    a [ngx_http_connection_t] that belongs to the caller, and [Q] holds of
    [c->buffer] if [hc->busy] is NULL, of [hc->busy->buf] otherwise. *)
Definition Src (own : mem -> region -> Prop) (m : mem) (c : val) (Q : val -> Prop) : Prop :=
  (forall v, Q v) \/
  exists hc bz cb hb, Q hb /\ own m (rg c 224) /\ fits_in c 224 /\ Facts m (rg c 224) [(0, Mint64, is hc); (168, Mint64, is cb)] /\
    own m (rg hc 56) /\ fits_in hc 56 /\ Facts m (rg hc 56) [(16, Mint64, is bz)] /\
    ((bz = Vnullptr /\ hb = cb) \/ (own m (rg bz 16) /\ fits_in bz 16 /\ Facts m (rg bz 16) [(0, Mint64, is hb)])).

Section Init.
  Context {TR : Run}.
  Variable ge : genv.
  Variables create palloc pcalloc destroy : fundef.
  Hypothesis U : Unit ge create palloc pcalloc destroy.
  Variable A : Alloc ge create palloc pcalloc.
  Local Notation own := (own _ _ _ _ A).
  Local Notation pool := (pool _ _ _ _ A).
  Local Notation E := empty_env.

  Lemma foff_cenv sid f : foff ge sid f =
    match cenv ! sid with
    | Some co => match co_su co, field_offset cenv f (co_members co) with Struct, Errors.OK r => Some r | _, _ => None end
    | None => None end.
  Proof. unfold foff. replace (genv_cenv ge) with cenv by (symmetry; apply (un_cenv _ _ _ _ _ U)). reflexivity. Qed.

  (** ** Calls *)

  Lemma fd_of id ta tr cc fd0 le m vf fd :
    (exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct_ptr ge b = Some fd0) ->
    eval_expr ge E le m (Evar id (Tfunction ta tr cc)) vf -> Genv.find_funct ge vf = Some fd -> fd = fd0.
  Proof.
    intros (b & Sy & Fp) Ev Ff. inv Ev. match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end.
    - match goal with H : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in H; discriminate H end.
    - match goal with H : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in H; inv H end; try discriminate.
      rewrite Genv.find_funct_find_funct_ptr in Ff. congruence.
  Qed.

  Lemma temp_val le m x ty v w : eval_expr ge E le m (Etempvar x ty) v -> le ! x = Some w -> v = w.
  Proof. intros H X. inv H; [congruence|]. match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end. Qed.

  Lemma cast_ptr v t1 t2 a1 a2 m w : sem_cast v (Tpointer t1 a1) (Tpointer t2 a2) m = Some w -> w = v.
  Proof. unfold sem_cast. cbn. destruct v; try discriminate; destruct Archi.ptr64; congruence. Qed.

  Lemma null_val le m v : eval_expr ge E le m (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) v -> v = Vnullptr.
  Proof.
    intros H. inv H; [|match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    match goal with H : eval_expr _ _ _ _ _ _ |- _ => inv H; [|match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end] end.
    match goal with H : sem_cast _ _ _ _ = Some _ |- _ => vm_compute in H; injection H as <- end. reflexivity.
  Qed.

  (** [x == NULL]. *)
  Lemma test_null le m x t v0 v bb : eval_expr ge E le m (Ebinop Oeq (Etempvar x (tptr t)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) v ->
    le ! x = Some v0 -> bool_val v tint m = Some bb -> (v0 = Vnullptr -> bb = true) /\ (forall b o, v0 = Vptr b o -> bb = false).
  Proof.
    intros H X B. inv H; [|match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => pose proof (temp_val _ _ _ _ _ _ H X) as ->; clear H end.
    match goal with H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => apply null_val in H; subst end.
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename H into S end.
    split.
    - intros ->. vm_compute in S. injection S as <-. vm_compute in B. injection B as <-. reflexivity.
    - intros b o ->. unfold sem_binary_operation, sem_cmp in S. cbn in S. unfold cmp_ptr in S. cbn in S.
      destruct (Mem.valid_pointer m b (Ptrofs.unsigned o) || Mem.valid_pointer m b (Ptrofs.unsigned o - 1))%bool eqn:Q; cbn in S; try discriminate S.
      injection S as <-. vm_compute in B. injection B as <-. reflexivity.
  Qed.

  Lemma f_rd le m x d ch a v w p n L : lvp ge a = Some (x, d, Full) -> le ! x = Some p -> fits_in p n -> access_mode (typeof a) = By_value ch ->
    Facts m (rg p n) L -> In (d, ch, is w) L -> eval_expr ge E le m a v -> v = w.
  Proof.
    intros Lv X Ft Am F If Ev. destruct p as [| | | | |b o]; try contradiction. cbn [fits_in rg] in *.
    unfold Facts in F. rewrite Forall_forall in F. specialize (F _ If).
    cbn in F. destruct F as (D0 & D1 & w' & Ld & ->). pose proof (size_chunk_pos ch). pose proof (Ptrofs.unsigned_range o).
    inv Ev; try (cbn in Lv; discriminate Lv).
    match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (lvp_sound _ _ _ _ _ _ _ _ _ _ Lv X _ _ _ H) as (-> & -> & ->) end.
    match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; try congruence end.
    match goal with H : access_mode _ = By_value _ |- _ => rewrite Am in H; inv H end.
    match goal with H : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in H; destruct (zle _ _); [|discriminate H];
      replace (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) with (Ptrofs.unsigned o + d) in H
        by (unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr d) by lia; rewrite Ptrofs.unsigned_repr by lia; reflexivity) end.
    congruence.
  Qed.

  (** [if (p)]. *)
  Lemma ptr_true v t m bb : bool_val v (tptr t) m = Some bb -> (v = Vnullptr -> bb = false) /\ (fits_in v 0 -> bb = true).
  Proof.
    intros B. split; [intros ->; vm_compute in B; congruence|]. destruct v; try contradiction. intros _. unfold bool_val in B. cbn in B. change Archi.ptr64 with true in B. cbn in B.
    destruct (Mem.weak_valid_pointer _ _ _); congruence.
  Qed.

  Lemma keeps_refl m : keeps own m m.
  Proof. intros x H. split; [exact H|]. apply Mem.unchanged_on_refl. Qed.
  Lemma keeps_trans a b c : keeps own a b -> keeps own b c -> keeps own a c.
  Proof. intros H1 H2 x H. destruct (H1 x H) as [X1 X2]. destruct (H2 x X1) as [Y1 Y2]. split; [exact Y1|]. eapply Mem.unchanged_on_trans; eassumption. Qed.

  Lemma call_fd fd le f id k m v m' args K : K = Kcall id f E le k -> ran ge K (Callstate fd args K m) v m' -> returns ge fd args m v m'.
  Proof. intros -> H. eexists. split; [|exact (ran_ret _ _ _ _ _ H)]. exact I. Qed.

  (** ** The state while the request is being filled *)
  Section Fill.
    Variable m0 : mem.
    Variables (b : block) (o : ptrofs) (p : val).
    Definition R : region := (b, Ptrofs.unsigned o, 1344).

    Record J (L : list fact) (m : mem) : Prop := mkJ {
      j_keep : keeps own m0 m;
      j_apart : forall x, own m0 x -> apart x R;
      j_own : own m R;
      j_pool : pool m p;
      j_al : (8 | Ptrofs.unsigned o);
      j_fit : Ptrofs.unsigned o + 1344 <= Ptrofs.max_unsigned;
      j_facts : Facts m R L }.

    Lemma at_ofs d L m : J L m -> 0 <= d <= 1344 -> Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d.
    Proof.
      intros H D. pose proof (j_fit _ _ H). pose proof (Ptrofs.unsigned_range o). unfold Ptrofs.add.
      rewrite (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia.
    Qed.

    Lemma j_frame L m m' : J L m -> keeps own m m' -> pool m' p -> J L m'.
    Proof.
      intros [K Ap O P Al Ft F] K' P'. destruct (K' R O) as [O' U']. constructor; auto; [eapply keeps_trans; eassumption|]. eapply facts_unch; eassumption.
    Qed.

    Lemma j_store L L' m m' ch d v : J L m -> 0 <= d -> d + size_chunk ch <= 1344 -> Mem.store ch m b (Ptrofs.unsigned o + d) v = Some m' ->
      Facts m' R L' -> J L' m'.
    Proof.
      intros [K Ap O P Al Ft F] D0 D1 S F'.
      assert (I : forall i, Ptrofs.unsigned o + d <= i < Ptrofs.unsigned o + d + size_chunk ch -> inr R b i) by (intros i Hi; cbn; lia).
      constructor; auto.
      - intros x X. destruct (K x X) as [X1 X2]. split; [exact (al_own_store _ _ _ _ A _ _ _ _ _ _ _ _ X1 O I S)|].
        eapply Mem.unchanged_on_trans; [exact X2|]. eapply Mem.store_unchanged_on; [exact S|]. intros i Hi C. exact (Ap x X _ _ C (I i Hi)).
      - exact (al_own_store _ _ _ _ A _ _ _ _ _ _ _ _ O O I S).
      - exact (al_pool_store _ _ _ _ A _ _ _ _ _ _ _ _ P O I S).
    Qed.

    Definition at_ (d : Z) : val := Vptr b (Ptrofs.add o (Ptrofs.repr d)).
    Lemma at_0 : Vptr b o = at_ 0.
    Proof. unfold at_. rewrite Ptrofs.add_zero. reflexivity. Qed.

    Variables (K0 : cont) (P : val -> mem -> Prop) (f : function).
    Local Notation Post := (Post ge K0 P).

    Lemma a_full a1 a2 k le m L x dx d ch : lvp ge a1 = Some (x, d, Full) -> le ! x = Some (at_ dx) -> access_mode (typeof a1) = By_value ch ->
      ((0 <=? dx + d) && (dx + d + size_chunk ch <=? 1344))%bool = true -> J L m ->
      (forall m', J (drop (dx + d) ch L) m' -> Post (State f Sskip k E le m')) -> Post (State f (Sassign a1 a2) k E le m).
    Proof.
      intros Lv X Am D HJ H. apply andb_prop in D. rewrite !Z.leb_le in D. pose proof (size_chunk_pos ch).
      apply p_assign. intros b1 o1 bf v2 v m' L1 _ _ As. destruct (lvp_sound _ _ _ _ _ _ _ _ _ _ Lv X _ _ _ L1) as (-> & -> & ->). rewrite add_repr in As.
      inv As; [|congruence]. match goal with H : access_mode _ = By_value _ |- _ => rewrite Am in H; inv H end.
      match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => rename H into S end. unfold Mem.storev in S.
      destruct (zle _ _); [|discriminate S]. rewrite (at_ofs (dx + d) _ _ HJ) in S by lia.
      apply H. eapply j_store; [exact HJ|apply D|apply D|exact S|]. exact (facts_same _ _ _ _ _ _ _ _ _ S (j_facts _ _ HJ)).
    Qed.

    Lemma a_new Q a1 a2 k le m L x dx d ch : lvp ge a1 = Some (x, d, Full) -> le ! x = Some (at_ dx) -> access_mode (typeof a1) = By_value ch ->
      ((0 <=? dx + d) && (dx + d + size_chunk ch <=? 1344))%bool = true -> J L m ->
      (forall v2 v, eval_expr ge E le m a2 v2 -> sem_cast v2 (typeof a2) (typeof a1) m = Some v -> Q (Val.load_result ch v)) ->
      (forall m', J ((dx + d, ch, Q) :: drop (dx + d) ch L) m' -> Post (State f Sskip k E le m')) -> Post (State f (Sassign a1 a2) k E le m).
    Proof.
      intros Lv X Am D HJ Hq H. apply andb_prop in D. rewrite !Z.leb_le in D. pose proof (size_chunk_pos ch).
      apply p_assign. intros b1 o1 bf v2 v m' L1 E2 C As. destruct (lvp_sound _ _ _ _ _ _ _ _ _ _ Lv X _ _ _ L1) as (-> & -> & ->). rewrite add_repr in As.
      inv As; [|congruence]. match goal with H : access_mode _ = By_value _ |- _ => rewrite Am in H; inv H end.
      match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => rename H into S end. unfold Mem.storev in S.
      destruct (zle _ _); [|discriminate S]. rewrite (at_ofs (dx + d) _ _ HJ) in S by lia.
      apply H. eapply j_store; [exact HJ|apply D|apply D|exact S|].
      exact (facts_new _ _ _ _ _ _ _ _ _ _ ltac:(apply D) ltac:(apply D) (Hq _ _ E2 C) S (j_facts _ _ HJ)).
    Qed.

    Lemma a_bits a1 a2 k le m L x dx d q w : lvp ge a1 = Some (x, d, Bits I32 Unsigned q w) -> le ! x = Some (at_ dx) -> typeof a1 = tint ->
      ((0 <=? dx + d) && (dx + d + 4 <=? 1344))%bool = true -> J L m ->
      (exists L1 ps L2, L = L1 ++ (dx + d, Mint32, bits0 ps) :: L2 /\ forallb (clear_of (dx + d) Mint32) (L1 ++ L2) = true /\ Forall (fun i => i < q \/ q + w <= i) ps) \/
        drop (dx + d) Mint32 L = L ->
      (forall m', J L m' -> Post (State f Sskip k E le m')) -> Post (State f (Sassign a1 a2) k E le m).
    Proof.
      intros Lv X Ty D HJ Ps H. apply andb_prop in D. rewrite !Z.leb_le in D.
      apply p_assign. intros b1 o1 bf v2 v m' L1 _ _ As. destruct (lvp_sound _ _ _ _ _ _ _ _ _ _ Lv X _ _ _ L1) as (-> & -> & ->). rewrite add_repr in As.
      rewrite Ty in As. inv As. match goal with H : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv H end.
      cbn [bitsize_intsize bitsize_carrier chunk_for_carrier] in *.
      match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => rename H into S end.
      match goal with H : Mem.loadv _ _ _ = Some _ |- _ => rename H into Ld end. unfold Mem.storev in S. unfold Mem.loadv in Ld.
      destruct (zle _ _); [|discriminate S]. rewrite (at_ofs (dx + d) _ _ HJ) in S, Ld by lia.
      change (first_bit I32 q w) with q in S. apply H. apply (j_store L L m m' Mint32 (dx + d) _ HJ (proj1 D) (proj2 D) S). destruct Ps as [(M1 & ps & M2 & -> & C & F)|Dr].
      - eapply facts_bits; [| | |exact F|exact Ld|exact S|exact C|exact (j_facts _ _ HJ)]; lia.
      - rewrite <- Dr. exact (facts_same _ _ _ _ _ _ _ _ _ S (j_facts _ _ HJ)).
    Qed.

    (** Reading a field that holds a known value. *)
    Lemma rd le m L x dx d ch a v w : lvp ge a = Some (x, d, Full) -> le ! x = Some (at_ dx) -> access_mode (typeof a) = By_value ch ->
      J L m -> In (dx + d, ch, is w) L -> eval_expr ge E le m a v -> v = w.
    Proof.
      intros Lv X Am HJ I Ev. pose proof (j_facts _ _ HJ) as F. unfold Facts in F. rewrite Forall_forall in F. specialize (F _ I).
      cbn in F. destruct F as (D0 & D1 & w' & Ld & ->). pose proof (size_chunk_pos ch).
      inv Ev; try (cbn in Lv; discriminate Lv).
      match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (lvp_sound _ _ _ _ _ _ _ _ _ _ Lv X _ _ _ H) as (-> & -> & ->) end.
      match goal with H : deref_loc _ _ _ _ _ _ |- _ => rewrite add_repr in H; inv H; try congruence end.
      match goal with H : access_mode _ = By_value _ |- _ => rewrite Am in H; inv H end.
      match goal with H : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in H; destruct (zle _ _); [|discriminate H]; rewrite (at_ofs (dx + d) _ _ HJ) in H by lia end.
      congruence.
    Qed.
  End Fill.

  (** ** [ngx_list_init] *)

  Definition outside (lo n : Z) (x : fact) : bool := let '(d, ch, _) := x in (d + size_chunk ch <=? lo) || (lo + n <=? d).
  Lemma drop_out lo n L d ch : forallb (outside lo n) L = true -> lo <= d -> d + size_chunk ch <= lo + n -> drop d ch L = L.
  Proof.
    intros H D0 D1. unfold drop. induction L as [|[[d1 ch1] P] L IH]; [reflexivity|]. cbn in *. apply andb_prop in H. destruct H as [H1 H2]. rewrite (IH H2).
    apply Bool.orb_true_iff in H1. rewrite !Z.leb_le in H1.
    replace ((d1 + size_chunk ch1 <=? d) || (d + size_chunk ch <=? d1))%bool with true; [reflexivity|]. symmetry. apply Bool.orb_true_iff. rewrite !Z.leb_le. lia.
  Qed.

  Lemma mul_long v1 v2 m v : sem_binary_operation ge Omul v1 tulong v2 tulong m = Some v -> exists n, v = Vlong n.
  Proof.
    intros H. cbn in H. unfold sem_mul, sem_binarith in H. cbn in H.
    assert (C : forall x, sem_cast (Vlong x) tulong (Tlong Unsigned noattr) m = Some (Vlong x)) by reflexivity.
    destruct v1; cbn in H; try discriminate H; destruct v2; cbn in H; try discriminate H; rewrite ?C in H; try discriminate H.
    injection H as <-. eauto.
  Qed.
  Lemma cast_long n m w : sem_cast (Vlong n) tulong tulong m = Some w -> w = Vlong n.
  Proof. intros H. change (Some (Vlong n) = Some w) in H. congruence. Qed.

  Lemma no_lv e le m a v : (forall b o bf, ~ eval_lvalue ge e le m a b o bf) -> eval_expr ge e le m a v ->
    match a with
    | Ebinop op a1 a2 _ => exists v1 v2, eval_expr ge e le m a1 v1 /\ eval_expr ge e le m a2 v2 /\ sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v
    | Eaddrof a1 _ => exists b o, eval_lvalue ge e le m a1 b o Full /\ v = Vptr b o
    | Esizeof t _ => v = Vptrofs (Ptrofs.repr (sizeof ge t))
    | _ => True
    end.
  Proof. intros N H. inv H; eauto 8; exfalso; eapply N; eassumption. Qed.

  (** Two arguments: a pointer in a temporary, a size. *)
  Lemma args2 le m x t a2 s al v0 : eval_exprlist ge E le m (Etempvar x (tptr t) :: a2 :: nil) (tptr s :: tulong :: nil) al ->
    le ! x = Some v0 -> typeof a2 = tulong -> (forall v, eval_expr ge E le m a2 v -> exists n, v = Vlong n) -> exists n, al = [v0; Vlong n] /\ eval_expr ge E le m a2 (Vlong n).
  Proof.
    intros H X T N. inv H. match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => pose proof (temp_val _ _ _ _ _ _ H X) as -> end.
    match goal with H : sem_cast _ (typeof (Etempvar _ _)) _ _ = Some _ |- _ => apply cast_ptr in H; subst end.
    match goal with H : eval_expr _ _ _ _ a2 _ |- _ => destruct (N _ H) as [n ->]; exists n; split; [|exact H] end.
    match goal with H : sem_cast (Vlong _) _ _ _ = Some _ |- _ => rewrite T in H; apply cast_long in H; subst end. reflexivity.
  Qed.

  (** One step of the function: the temporaries whose value is known are
      kept across a [Sset]. *)
  Ltac temps :=
    match goal with |- Post _ _ _ (State _ _ _ _ (PTree.set ?id ?v ?le) _) =>
      repeat match goal with H : le ! ?x = Some ?w |- _ =>
        first [ assert ((PTree.set id v le) ! x = Some w) by (rewrite PTree.gso; [exact H|vm_compute; discriminate]); clear H | clear H ] end;
      let le' := fresh "le" in set (le' := PTree.set id v le) in *; clearbody le' end.
  Ltac lv := cbn [lvp typeof]; rewrite ?foff_cenv; match goal with |- ?l = _ => let r := eval vm_compute in l in change l with r end; reflexivity.
  Ltac fits := first [vm_compute; reflexivity|apply andb_true_intro; change Mptr with Mint64; rewrite !Z.leb_le; cbn [size_chunk]; lia].
  Ltac any := apply p_set; let v := fresh "v" in intros v _; temps.
  Ltac seqs := repeat (apply p_seq || apply p_skip).

  Lemma list_runs m0 b o p L dl n sz K m : is_call_cont K -> J m0 b o p L m -> forallb (outside dl 56) L = true -> 0 <= dl -> dl + 56 <= 1344 ->
    Post ge K (fun _ m' => J m0 b o p L m') (Callstate (Internal f_ngx_list_init) [at_ b o dl; p; n; sz] K m).
  Proof.
    intros CK HJ Out D0 D1. apply p_entry. intros e le m1 En. inv En.
    match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [f_ngx_list_init fn_params bind_parameter_temps] in H; injection H as H end.
    assert (Hl : le ! _list = Some (at_ b o dl)) by (subst le; reflexivity).
    assert (Hp : le ! _pool = Some p) by (subst le; reflexivity).
    match goal with H : _ = le |- _ => clear H end. cbn [fn_body f_ngx_list_init]. set (F := f_ngx_list_init).
    assert (Dr : forall d ch, 0 <= d -> d + size_chunk ch <= 56 -> drop (dl + d) ch L = L) by (intros d ch X1 X2; apply (drop_out dl 56); [exact Out|lia|lia]).
    seqs. apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ (un_palloc _ _ _ _ _ U) Ef Ff) as ->. clear Ef Ff vf.
    destruct (args2 _ _ _ _ _ _ _ _ Ea Hp eq_refl) as (n1 & -> & _).
    { intros v Ev. apply no_lv in Ev; [|intros ? ? ? X; inv X]. destruct Ev as (v1 & v2 & _ & _ & S). exact (mul_long _ _ _ _ S). }
    clear Ea. apply p_use; [cbn; lia|]. intros v m' R. apply (call_fd _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
    destruct (al_palloc _ _ _ _ A _ _ _ _ _ (j_pool _ _ _ _ _ _ HJ) R) as (Kp & Pp & _). pose proof (j_frame _ _ _ _ _ _ _ HJ Kp Pp) as HJ'. clear HJ R Kp Pp.
    cbn [set_opttemp]. temps.
    Ltac asl Dr := eapply a_full; [lv|eassumption|reflexivity|fits|eassumption|]; match goal with J1 : J _ _ _ _ _ _ |- _ => clear J1 end;
      let m := fresh "m" in let J1 := fresh "HJ" in intros m J1; rewrite Dr in J1 by (change Mptr with Mint64; cbn [size_chunk]; lia).
    seqs. asl Dr. seqs. any. seqs. apply p_if. intros _ bb _ _. destruct bb.
    { apply p_return. intros _ vr _ _. cbn [call_cont]. rewrite (is_call_same K CK). apply p_ret. assumption. }
    seqs. asl Dr. seqs. asl Dr. seqs. asl Dr. seqs. asl Dr. seqs. asl Dr. seqs. asl Dr. seqs.
    apply p_return. intros _ vr _ _. cbn [call_cont]. rewrite ?(is_call_same K CK). apply p_ret. assumption.
  Qed.

  (** ** [ngx_http_alloc_request] *)

  Lemma drop_id d ch L : forallb (clear_of d ch) L = true -> drop d ch L = L.
  Proof. unfold drop. induction L as [|f L IH]; [reflexivity|]. cbn. intros H. apply andb_prop in H. destruct H as [-> H]. rewrite (IH H). reflexivity. Qed.

  Lemma j_incl m0 b o p L L' m : J m0 b o p L m -> incl L' L -> J m0 b o p L' m.
  Proof. intros [K Ap O P Al Ft F] I. constructor; auto. unfold Facts in *. rewrite Forall_forall in *. auto. Qed.

  Lemma cast_kept v t1 t2 a1 a2 m w : sem_cast v (Tpointer t1 a1) (Tpointer t2 a2) m = Some w -> w = v /\ Val.load_result Mint64 w = w.
  Proof. intros H. split; [exact (cast_ptr _ _ _ _ _ _ _ H)|]. unfold sem_cast in H. cbn in H. destruct v; try discriminate H; injection H as <-; reflexivity. Qed.

  Lemma size_req : Vptrofs (Ptrofs.repr (sizeof ge treq)) = Vlong (Int64.repr 1344).
  Proof. rewrite (un_cenv _ _ _ _ _ U). vm_compute. reflexivity. Qed.

  Ltac noev H := inv H; [|match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end].
  Lemma const_val le m n v : eval_expr ge E le m (Econst_int n tint) v -> v = Vint n.
  Proof. intros H. noev H. reflexivity. Qed.
  Lemma neg1_val le m v w : eval_expr ge E le m (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) v -> sem_cast v tint tlong m = Some w -> w = Vlong (Int64.repr (-1)).
  Proof.
    intros H C. noev H. match goal with X : eval_expr _ _ _ _ _ _ |- _ => apply const_val in X; subst end.
    match goal with X : sem_unary_operation _ _ _ _ = Some _ |- _ => vm_compute in X; injection X as <- end. vm_compute in C. injection C as <-. reflexivity.
  Qed.

  Lemma zero_part_ok : Forall (fun f : fact => let '(d, ch, P) := f in 0 <= d /\ d + size_chunk ch <= 1344 /\ (align_chunk ch | d) /\ (align_chunk ch | 8) /\ P (zval ch)) zero_part.
  Proof.
    unfold zero_part. cbn [map upto null_at app seq Z.of_nat]. unfold null_at.
    repeat apply Forall_cons; try apply Forall_nil; cbn [size_chunk].
    all: split; [lia|]; split; [lia|]; split; [match goal with |- (_ | ?d) => first [exists (d / 8); vm_compute; reflexivity | exists (d / 4); vm_compute; reflexivity] end|].
    all: split; [first [exists 1; reflexivity|exists 2; reflexivity]|].
    all: first [vm_compute; reflexivity | exists Int.zero; split; [vm_compute; reflexivity|]; repeat constructor; try lia; vm_compute; reflexivity].
  Qed.

  (** [init], and [r->header_in]. *)
  Definition init_h (Q : val -> Prop) : list fact := (96, Mint64, Q) :: init.
  Definition PA (Q : val -> Prop) (m0 : mem) (v : val) (m' : mem) : Prop := v = Vnullptr \/ exists b o p, v = Vptr b o /\ J m0 b o p (init_h Q) m'.

  Definition PA_identity (Q : val -> Prop) (m0 : mem) (c v : val) (m' : mem) : Prop :=
    v = Vnullptr \/ exists b o p, v = Vptr b o /\
    J m0 b o p ([(8, Mint64, is c); (984, Mint64, is (Vptr b o));
      (88, Mint64, is p)] ++ init_h Q) m'.

  Ltac know := match goal with |- Post _ _ _ (State _ _ _ _ (PTree.set ?id ?v ?le) _) => pose proof (PTree.gss id v le) end; temps.
  Ltac setv := apply p_set; let v := fresh "v" in let Ev := fresh "Ev" in intros v Ev; eapply temp_val in Ev; [|eassumption]; subst v; know.
  Ltac retnull CK := apply p_return; let v2 := fresh in let v := fresh in let Ev := fresh in let C := fresh in
    intros v2 v Ev C; apply null_val in Ev; subst v2; cbn [typeof fn_return f_ngx_http_alloc_request f_ngx_http_create_request] in C; apply cast_ptr in C; subst v;
    cbn [call_cont]; rewrite ?(is_call_same _ CK); apply p_ret; left; reflexivity.
  Ltac size := cbn [ksize]; lia.
  Ltac asg := eapply a_full with (dx := 0); [lv|eassumption|reflexivity|fits|eassumption|];
    match goal with J1 : J _ _ _ _ _ _ |- _ => clear J1 end;
    let m := fresh "m" in let J1 := fresh "HJ" in intros m J1; rewrite drop_id in J1 by (vm_compute; reflexivity).
  Ltac getpool := apply p_set; let v := fresh "v" in let Ev := fresh "Ev" in intros v Ev;
    eapply rd with (dx := 0) in Ev; [|lv|eassumption|reflexivity|eassumption|solve [repeat (first [left; reflexivity|right])]]; subst v; know.

  Lemma args_list le m a pl n sz al b o d t : eval_exprlist ge E le m (Eaddrof a (tptr (Tstruct _ngx_list_t_s noattr)) :: Etempvar pl (tptr (Tstruct _ngx_pool_s noattr)) :: n :: sz :: nil)
      (tptr (Tstruct _ngx_list_t_s noattr) :: tptr (Tstruct _ngx_pool_s noattr) :: tulong :: tulong :: nil) al ->
    lvp ge a = Some (_r, d, Full) -> le ! _r = Some (at_ b o 0) -> le ! pl = Some t -> exists v1 v2, al = [at_ b o (0 + d); t; v1; v2].
  Proof.
    intros H Lv X Y. repeat match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => pose proof (temp_val _ _ _ _ _ _ H Y) as -> end.
    match goal with H : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => apply no_lv in H; [|intros ? ? ? Z; inv Z]; destruct H as (b1 & o1 & L1 & ->) end.
    destruct (lvp_sound _ _ _ _ _ _ _ _ _ _ Lv X _ _ _ L1) as (-> & -> & _). rewrite add_repr in *.
    repeat match goal with H : sem_cast _ (typeof (Etempvar _ _)) _ _ = Some _ |- _ => apply cast_ptr in H; subst | H : sem_cast _ (typeof (Eaddrof _ _)) _ _ = Some _ |- _ => apply cast_ptr in H; subst end.
    eauto.
  Qed.

  (** A list initialised in place: either branch of the test on its result
      is taken with the same facts. *)
  Ltac list_step CK := seqs; getpool; seqs; apply p_call with (1 := eq_refl);
    let vf := fresh in let args := fresh in let fd := fresh in let Ef := fresh in let Ea := fresh in let Ff := fresh in intros vf args fd Ef Ea Ff;
    pose proof (fd_of _ _ _ _ _ _ _ _ _ (un_list _ _ _ _ _ U) Ef Ff); subst fd; clear Ef Ff;
    eapply args_list in Ea; [|lv|eassumption|eassumption]; destruct Ea as (? & ? & ->);
    apply p_use; [size|]; let v := fresh in let mm := fresh "m" in let R := fresh in intros v mm R;
    match goal with J1 : J _ _ _ _ _ _ |- _ => eapply list_runs in R; [|exact I|exact J1|vm_compute; reflexivity|lia|lia]; clear J1 end;
    let J1 := fresh "HJ" in rename R into J1;
    cbn [set_opttemp]; know; seqs; apply p_if; let bz := fresh in intros _ bz _ _; destruct bz;
    [seqs; getpool; seqs; apply p_call with (1 := eq_refl); intros ? ? ? _ _ _; apply p_use; [size|]; intros ? ? _; cbn [set_opttemp]; seqs; retnull CK|].

  (** An array of the request, from [ngx_pcalloc]. *)
  Ltac array_step CK := seqs; apply p_call with (1 := eq_refl);
    let vf := fresh in let args := fresh in let fd := fresh in let Ef := fresh in let Ea := fresh in let Ff := fresh in intros vf args fd Ef Ea Ff;
    pose proof (fd_of _ _ _ _ _ _ _ _ _ (un_pcalloc _ _ _ _ _ U) Ef Ff); subst fd; clear Ef Ff;
    eapply args2 in Ea; [|eassumption|reflexivity|let Es := fresh in intros ? Es; apply no_lv in Es; [|intros ? ? ? X; inv X]; destruct Es as (? & ? & _ & _ & Es); exact (mul_long _ _ _ _ Es)];
    destruct Ea as (? & -> & _);
    apply p_use; [size|]; let v := fresh in let mm := fresh "m" in let R := fresh in intros v mm R;
    apply (call_fd _ _ _ _ _ _ _ _ _ _ eq_refl) in R;
    match goal with J1 : J _ _ _ _ _ _ |- _ =>
      let Kq := fresh in let Pq := fresh in destruct (al_pcalloc _ _ _ _ A _ _ _ _ _ (j_pool _ _ _ _ _ _ J1) R) as (Kq & Pq & _);
      apply (j_frame _ _ _ _ _ _ _ J1 Kq) in Pq; clear J1 Kq; let J2 := fresh "HJ" in rename Pq into J2 end; clear R;
    cbn [set_opttemp]; know; seqs; asg; seqs; any; seqs; apply p_if; let bz := fresh in intros _ bz _ _; destruct bz;
    [seqs; getpool; seqs; apply p_call with (1 := eq_refl); intros ? ? ? _ _ _; apply p_use; [size|]; intros ? ? _; cbn [set_opttemp]; seqs; retnull CK|].
  Ltac new w := eapply a_new with (Q := is w) (dx := 0); [lv|eassumption|reflexivity|fits|eassumption|
      let v2 := fresh "v" in let v := fresh "v" in let Ev := fresh "Ev" in let C := fresh "C" in intros v2 v Ev C;
      first [apply const_val in Ev; subst v2; vm_compute in C; injection C as <-; reflexivity|rewrite (neg1_val _ _ _ _ Ev C); reflexivity]
     |match goal with J1 : J _ _ _ _ _ _ |- _ => clear J1 end;
      let m := fresh "m" in let J1 := fresh "HJ" in intros m J1; rewrite drop_id in J1 by (vm_compute; reflexivity)].
  (** A bitfield of the unit that holds the four URI flags. *)
  Ltac flags := eapply a_bits with (dx := 0); [lv|eassumption|reflexivity|fits|eassumption
     |left; eexists (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: map null_at (upto 26 168) ++ [null_at 408; (440, Mint32, bits0 [0; 1; 2]); null_at 952]), _, _;
      split; [reflexivity|]; split; [vm_compute; reflexivity|]; repeat constructor; lia
     |match goal with J1 : J _ _ _ _ _ _ |- _ => clear J1 end; let m := fresh "m" in let J1 := fresh "HJ" in intros m J1].

  Theorem alloc_runs_identity Q m0 c K : is_call_cont K -> ready _ _ _ _ A m0 -> Src own m0 c Q -> Post ge K (PA_identity Q m0 c) (Callstate (Internal f_ngx_http_alloc_request) [c] K m0).
  Proof.
    intros CK Rd HS. apply p_entry. intros e le m1 En. inv En.
    match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end. rename m1 into m0.
    match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [f_ngx_http_alloc_request fn_params bind_parameter_temps] in H; injection H as H end.
    assert (Hc : le ! _c = Some c) by (subst le; reflexivity). match goal with H : _ = le |- _ => clear H end.
    repeat match goal with H : list_norepet _ |- _ => clear H | H : list_disjoint _ _ |- _ => clear H end.
    cbn [fn_body f_ngx_http_alloc_request]. set (F := f_ngx_http_alloc_request).
    (* hc = c->data *)
    seqs. apply p_set. intros hc Ev.
    assert (HS' : (forall v, Q v) \/ exists bz cb hb, Q hb /\ own m0 (rg c 224) /\ fits_in c 224 /\ Facts m0 (rg c 224) [(0, Mint64, is hc); (168, Mint64, is cb)] /\
      own m0 (rg hc 56) /\ fits_in hc 56 /\ Facts m0 (rg hc 56) [(16, Mint64, is bz)] /\
      ((bz = Vnullptr /\ hb = cb) \/ (own m0 (rg bz 16) /\ fits_in bz 16 /\ Facts m0 (rg bz 16) [(0, Mint64, is hb)]))).
    { destruct HS as [Hq|(hc1 & bz & cb & hb & Hq & Oc & Fc & Lc & Oh & Fh & Lh & Hb)]; [left; exact Hq|right].
      eapply f_rd in Ev; [|lv|eassumption|exact Fc|reflexivity|exact Lc|left; reflexivity]. subst hc1. exists bz, cb, hb. auto 10. }
    clear HS Ev. rename HS' into HS. know. seqs. any. seqs. any. seqs. any. seqs. any. seqs. any. seqs. any. seqs.
    (* pool = ngx_create_pool(...) *)
    apply p_call with (1 := eq_refl). intros vf args fd Ef _ Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ (un_create _ _ _ _ _ U) Ef Ff) as ->. clear Ef Ff vf.
    apply p_use; [size|]. intros p mp R. apply (call_fd _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
    destruct (al_create _ _ _ _ A _ _ _ _ Rd R) as [Kp Pp]. clear R args. cbn [set_opttemp]. know. seqs. setv. seqs.
    apply p_if. intros vt bb Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. destruct Ev as [Tn _].
    destruct bb; [retnull CK|]. destruct Pp as [E0|Pp]; [discriminate (Tn E0)|]. clear Tn Bv vt.
    (* r = ngx_pcalloc(pool, sizeof( *r)) *)
    seqs. apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ (un_pcalloc _ _ _ _ _ U) Ef Ff) as ->. clear Ef Ff vf.
    eapply args2 in Ea; [|eassumption|reflexivity|].
    2: { intros vs Es. apply no_lv in Es; [|intros ? ? ? X; inv X]. rewrite size_req in Es. eauto. }
    destruct Ea as (n1 & -> & En). apply no_lv in En; [|intros ? ? ? X; inv X]. rewrite size_req in En. injection En as ->.
    apply p_use; [size|]. intros rv mr R. apply (call_fd _ _ _ _ _ _ _ _ _ _ eq_refl) in R.
    destruct (al_pcalloc _ _ _ _ A _ _ _ _ _ Pp R) as (Kp2 & Pp2 & Rr). clear R Pp.
    pose proof (keeps_trans _ _ _ Kp Kp2) as Kp3. cbn [set_opttemp]. know. seqs. setv. seqs.
    apply p_if. intros vt bb Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. destruct Ev as [Tn Tp].
    destruct Rr as [->|(b & o & -> & Al & Ft & Ow & Ap & Zr)].
    { rewrite (Tn eq_refl). seqs. apply p_call with (1 := eq_refl). intros vf args fd _ _ _. apply p_use; [size|]. intros vd md _. cbn [set_opttemp]. seqs. retnull CK. }
    rewrite (Tp b o eq_refl). clear Tn Tp Bv vt.
    change (Int64.unsigned (Int64.repr 1344)) with 1344 in *.
    assert (HJ : J m0 b o p zero_part mr).
    { constructor; auto.
      - intros x X. apply Ap. apply Kp. exact X.
      - apply facts_zero; [exact Al|exact Zr|exact zero_part_ok]. }
    clear Ow Ap Zr Al Ft Kp Kp2 Kp3 Pp2 Rd. rewrite (at_0 b o) in *.
    (* the fields filled from the connection *)
    seqs. eapply a_new with (Q := is p) (dx := 0); [lv|eassumption|reflexivity|fits|eassumption| |].
    { intros w2 w Ev C. eapply temp_val in Ev; [|eassumption]. subst w2. destruct (cast_kept _ _ _ _ _ _ _ C) as [-> Lr]. exact Lr. }
    clear HJ. intros mq HJ. rewrite drop_id in HJ by (vm_compute; reflexivity).
    seqs. asg. seqs. asg.
    seqs. eapply a_new with (Q := is c) (dx := 0); [lv|eassumption|reflexivity|fits|eassumption| |].
    { intros w2 w Ev C. eapply temp_val in Ev; [|eassumption]. subst w2.
      destruct (cast_kept _ _ _ _ _ _ _ C) as [-> Lr]. exact Lr. }
    clear HJ. intros mc0 HJ. rewrite drop_id in HJ by (vm_compute; reflexivity).
    seqs. any. seqs. any. seqs. asg.
    seqs. any. seqs. any. seqs. asg. seqs. any. seqs. any. seqs. asg.
    seqs. asg.
    (* r->header_in *)
    match goal with |- Post _ _ _ (State _ _ _ _ _ ?x) => rename x into mhs end.
    match goal with |- Post _ _ _ (State _ _ _ _ _ ?m) => assert (Sm : (forall v, Q v) \/ exists bz cb hb, Q hb /\ fits_in c 224 /\ Facts m (rg c 224) [(0, Mint64, is hc); (168, Mint64, is cb)] /\
      fits_in hc 56 /\ Facts m (rg hc 56) [(16, Mint64, is bz)] /\ ((bz = Vnullptr /\ hb = cb) \/ (fits_in bz 16 /\ Facts m (rg bz 16) [(0, Mint64, is hb)]))) end.
    { destruct HS as [Hq|(bz & cb & hb & Hq & Oc & Fc & Lc & Oh & Fh & Lh & Hb)]; [left; exact Hq|right]. pose proof (j_keep _ _ _ _ _ _ HJ) as Kq.
      exists bz, cb, hb. split; [exact Hq|]. split; [exact Fc|]. split; [exact (facts_unch _ _ _ _ (proj2 (Kq _ Oc)) Lc)|]. split; [exact Fh|].
      split; [exact (facts_unch _ _ _ _ (proj2 (Kq _ Oh)) Lh)|]. destruct Hb as [Hb|(Ob & Fb & Lb)]; [left; exact Hb|right]. split; [exact Fb|exact (facts_unch _ _ _ _ (proj2 (Kq _ Ob)) Lb)]. }
    clear HS.
    seqs. apply p_set. intros v25 E25. match goal with H : ?l ! _hc = Some hc |- _ => assert (Hhc : id (l ! _hc = Some hc)) by exact H end. know. seqs. apply p_if. intros vt bz Ev Bv. eapply temp_val in Ev; [|eassumption]. subst vt.
    match goal with |- Post _ _ _ (State _ _ ?k _ ?l ?m) =>
      assert (Rest : forall l', l' ! _r = Some (at_ b o 0) -> (forall v, l' ! _t'3 = Some v -> Q v) -> Post ge K (PA_identity Q m0 c) (State F Sskip k E l' m)) end.
    2: {
      assert (B1 : bz = true -> (forall v, Q v) \/ exists hz hb, Q hb /\ fits_in hc 56 /\ Facts mhs (rg hc 56) [(16, Mint64, is hz)] /\ fits_in hz 16 /\ Facts mhs (rg hz 16) [(0, Mint64, is hb)]).
      { intros ->. destruct Sm as [Hq|(hz & cb & hb & Hq & Fc & Lc & Fh & Lh & Hb)]; [left; exact Hq|right].
        eapply f_rd in E25; [|lv|exact Hhc|exact Fh|reflexivity|exact Lh|left; reflexivity]. subst v25.
        destruct Hb as [[-> _]|[Fb Lb]]; [discriminate (proj1 (ptr_true _ _ _ _ Bv) eq_refl)|]. exists hz, hb. split; [exact Hq|]. split; [exact Fh|]. split; [exact Lh|]. split; [exact Fb|exact Lb]. }
      assert (B2 : bz = false -> (forall v, Q v) \/ exists cb, Q cb /\ fits_in c 224 /\ Facts mhs (rg c 224) [(0, Mint64, is hc); (168, Mint64, is cb)]).
      { intros ->. destruct Sm as [Hq|(hz & cb & hb & Hq & Fc & Lc & Fh & Lh & Hb)]; [left; exact Hq|right].
        eapply f_rd in E25; [|lv|exact Hhc|exact Fh|reflexivity|exact Lh|left; reflexivity]. subst v25.
        destruct Hb as [[_ ->]|[Fb Lb]]; [exists cb; auto|]. exfalso.
        assert (X : fits_in hz 0) by (clear - Fb; destruct hz; cbn in *; try contradiction; lia). discriminate (proj2 (ptr_true _ _ _ _ Bv) X). }
      clear E25 Bv Sm Hhc. destruct bz.
      - specialize (B1 eq_refl). clear B2. apply p_seq, p_set. intros w1 E1.
        assert (B3 : (forall v, Q v) \/ exists hb, Q hb /\ fits_in w1 16 /\ Facts mhs (rg w1 16) [(0, Mint64, is hb)]).
        { destruct B1 as [Hq|(hz & hb & Hq & Fh & Lh & Fb & Lb)]; [left; exact Hq|right].
          eapply f_rd in E1; [|lv|eassumption|exact Fh|reflexivity|exact Lh|left; reflexivity]. subst w1. exists hb. auto. }
        clear B1 E1. know. apply p_skip, p_seq, p_set. intros w2 E2.
        assert (B4 : Q w2).
        { destruct B3 as [Hq|(hb & Hq & Fb & Lb)]; [apply Hq|]. eapply f_rd in E2; [|lv|eassumption|exact Fb|reflexivity|exact Lb|left; reflexivity]. subst w2. exact Hq. }
        clear B3 E2. know. apply p_skip, p_set. intros w3 E3.
        assert (w3 = w2) as ->.
        { inv E3; [|match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end].
          match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => eapply temp_val in X; [|eassumption]; subst end.
          match goal with X : sem_cast _ _ _ _ = Some _ |- _ => apply cast_ptr in X; exact X end. }
        apply Rest; [rewrite PTree.gso by (vm_compute; discriminate); assumption|]. intros vq X. rewrite PTree.gss in X. injection X as <-. exact B4.
      - specialize (B2 eq_refl). clear B1. apply p_seq, p_set. intros w2 E2.
        assert (B4 : Q w2).
        { destruct B2 as [Hq|(cb & Hq & Fc & Lc)]; [apply Hq|]. eapply f_rd in E2; [|lv|eassumption|exact Fc|reflexivity|exact Lc|right; left; reflexivity]. subst w2. exact Hq. }
        clear B2 E2. know. apply p_skip, p_set. intros w3 E3.
        assert (w3 = w2) as ->.
        { inv E3; [|match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end].
          match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => eapply temp_val in X; [|eassumption]; subst end.
          match goal with X : sem_cast _ _ _ _ = Some _ |- _ => apply cast_ptr in X; exact X end. }
        apply Rest; [rewrite PTree.gso by (vm_compute; discriminate); assumption|]. intros vq X. rewrite PTree.gss in X. injection X as <-. exact B4. }
    clear bz Bv E25 Sm Hhc. repeat match goal with H : _ ! _ = Some _ |- _ => clear H end. intros l Hr Hq. seqs.
    eapply a_new with (Q := Q) (dx := 0); [lv|eassumption|reflexivity|fits|eassumption| |].
    { intros w2 w Ev C. destruct (cast_kept _ _ _ _ _ _ _ C) as [-> Lr]. change Mptr with Mint64. rewrite Lr. apply Hq. inv Ev; [assumption|]. match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end. }
    clear HJ Hq. intros mh HJ. rewrite drop_id in HJ by (vm_compute; reflexivity).
    (* the two lists of headers_out *)
    list_step CK. list_step CK.
    (* r->ctx *)
    seqs. getpool. seqs. any. array_step CK.
    (* cmcf, r->variables *)
    seqs. any. seqs. any. seqs. any. seqs. getpool. seqs. any. array_step CK.
    seqs. eapply a_new with (Q := is (Vptr b o)) (dx := 0); [lv|eassumption|reflexivity|fits|eassumption| |].
    { intros w2 w Ev C. eapply temp_val in Ev; [|eassumption]. subst w2.
      rewrite <- at_0 in C. destruct (cast_kept _ _ _ _ _ _ _ C) as [-> Lr]. exact Lr. }
    clear HJ. intros mm0 HJ. rewrite drop_id in HJ by (vm_compute; reflexivity).
    seqs. eapply a_bits with (dx := 0); [lv|eassumption|reflexivity|fits|eassumption|right; apply drop_id; vm_compute; reflexivity|].
    clear HJ. intros mc HJ.
    seqs. any. seqs. any. seqs. any. seqs. asg. seqs. any. seqs. asg.
    (* the values *)
    seqs. new (Vlong (Int64.repr 1)).
    seqs. new (Vlong (Int64.repr 1000)).
    seqs. new (Vlong (Int64.repr (-1))).
    seqs. new (Vlong (Int64.repr (-1))).
    seqs. asg. seqs. asg.
    seqs. eapply a_bits with (dx := 0); [lv|eassumption|reflexivity|fits|eassumption|right; apply drop_id; vm_compute; reflexivity|].
    clear HJ. intros mu HJ.
    seqs. flags. seqs. flags. seqs. asg. seqs.
    apply p_return. intros w2 w Ev C. eapply temp_val in Ev; [|eassumption]. subst w2. apply cast_ptr in C. subst w.
    cbn [call_cont]. rewrite (is_call_same _ CK). apply p_ret. right. exists b, o, p. split; [symmetry; apply at_0|].
    eapply j_incl; [eassumption|]. intros f I. unfold init_h, init in I.
    cbn [List.app List.In] in I |- *. tauto.
  Qed.

  Theorem alloc_runs Q m0 c K : is_call_cont K -> ready _ _ _ _ A m0 -> Src own m0 c Q -> Post ge K (PA Q m0) (Callstate (Internal f_ngx_http_alloc_request) [c] K m0).
  Proof.
    intros CK Rd Src v m' R.
    destruct (alloc_runs_identity Q m0 c K CK Rd Src v m' R) as [N|[b [o [p [V J0]]]]].
    - left; exact N.
    - right. exists b, o, p. split; [exact V|].
      eapply j_incl; [exact J0|]. intros f F. apply in_or_app; right; exact F.
  Qed.
End Init.

Print Assumptions alloc_runs_identity.
