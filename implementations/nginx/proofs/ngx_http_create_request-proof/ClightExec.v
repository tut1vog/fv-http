(** * Running a Clight function on known memory

    The theorems of [CreateRun] are about the calls that return.  To show
    that such a call exists, this file runs the function by computation.
    CompCert's [Mem.mem] does not compute well, so the interpreter works on
    a finite description of the memory:

    - [amem]: known cells, ranges that read as zero, ranges that can be
      written; [Rep m a]: the memory [m] is as [a] says;
    - [ev], [exec]: expressions and statements, for the part of Clight that
      the unit uses (no loop, no local variable in memory); [None] when
      something is not known;
    - [exec_sound]: an [exec] that ends is an execution of
      [Clight.step2]; [run_returns] states it for a call. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs Smallstep.
From compcert Require Import Ctypes Cop Clight.
From NginxFV Require Import RunTo ReqMem.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The memory *)

Record amem : Type := mkA {
  cells : list (memory_chunk * block * Z * val);
  zones : list (block * Z * Z);     (** first byte, end *)
  writ : list (block * Z * Z) }.

Definition cell_ok (m : mem) (c : memory_chunk * block * Z * val) : Prop := let '(ch, b, o, v) := c in Mem.load ch m b o = Some v.
Definition zone_ok (m : mem) (z : block * Z * Z) : Prop := let '(b, lo, hi) := z in Genv.read_as_zero m b lo (hi - lo).
Definition writ_ok (m : mem) (z : block * Z * Z) : Prop := let '(b, lo, hi) := z in Mem.range_perm m b lo hi Cur Writable.
Record Rep (m : mem) (a : amem) : Prop := mkRep {
  rep_c : Forall (cell_ok m) (cells a);
  rep_z : Forall (zone_ok m) (zones a);
  rep_w : Forall (writ_ok m) (writ a) }.

Definition covers (b : block) (lo hi : Z) (z : block * Z * Z) : bool :=
  let '(b', l, h) := z in Pos.eqb b b' && (l <=? lo) && (hi <=? h).
Lemma covers_sound b lo hi z : covers b lo hi z = true -> let '(b', l, h) := z in b' = b /\ l <= lo /\ hi <= h.
Proof. destruct z as [[b' l] h]. cbn. rewrite !andb_true_iff, Pos.eqb_eq, !Z.leb_le. intuition congruence. Qed.

Definition zeroval (ch : memory_chunk) : option val :=
  match ch with
  | Mint8unsigned | Mint8signed | Mint16unsigned | Mint16signed | Mint32 => Some (Vint Int.zero)
  | Mint64 => Some (Vlong Int64.zero)
  | _ => None
  end.
Definition aligned (ch : memory_chunk) (o : Z) : bool := o mod align_chunk ch =? 0.
Lemma aligned_sound ch o : aligned ch o = true -> (align_chunk ch | o).
Proof. unfold aligned. rewrite Z.eqb_eq. apply Z.mod_divide. destruct ch; discriminate. Qed.

Definition same (ch : memory_chunk) (b : block) (o : Z) (c : memory_chunk * block * Z * val) : bool :=
  let '(ch', b', o', _) := c in proj_sumbool (chunk_eq ch ch') && Pos.eqb b b' && (o =? o').
Definition aload (a : amem) (ch : memory_chunk) (b : block) (o : Z) : option val :=
  match find (same ch b o) (cells a) with
  | Some (_, _, _, v) => Some v
  | None => if existsb (covers b o (o + size_chunk ch)) (zones a) && aligned ch o then zeroval ch else None
  end.

Lemma aload_sound m a ch b o v : Rep m a -> aload a ch b o = Some v -> Mem.load ch m b o = Some v.
Proof.
  intros [C Z _] H. unfold aload in H. destruct (find _ _) as [[[[ch' b'] o'] v']|] eqn:F.
  - injection H as ->. apply find_some in F as [I S]. cbn in S. rewrite !andb_true_iff, Pos.eqb_eq, Z.eqb_eq in S.
    destruct S as [[S ->] ->]. destruct (chunk_eq ch ch'); [subst|discriminate S]. rewrite Forall_forall in C. exact (C _ I).
  - destruct (existsb _ _ && _) eqn:S; [|discriminate H]. rewrite andb_true_iff in S. destruct S as [S Al].
    apply existsb_exists in S as ([[b' l] h] & I & S). apply covers_sound in S as (-> & L1 & L2).
    rewrite Forall_forall in Z. specialize (Z _ I). cbn in Z. rewrite (Z ch o); [|lia|lia|exact (aligned_sound _ _ Al)].
    destruct ch; cbn in H; congruence.
Qed.

(** A store: what it overlaps is forgotten. *)
Definition off (b : block) (lo hi : Z) (c : memory_chunk * block * Z * val) : bool :=
  let '(ch, b', o, _) := c in negb (Pos.eqb b' b) || (o + size_chunk ch <=? lo) || (hi <=? o).
Definition cut (b : block) (lo hi : Z) (z : block * Z * Z) : list (block * Z * Z) :=
  let '(b', l, h) := z in if negb (Pos.eqb b' b) || (h <=? lo) || (hi <=? l) then [z] else [(b', l, Z.min h lo); (b', Z.max l hi, h)].
Definition astore (a : amem) (ch : memory_chunk) (b : block) (o : Z) (v : val) : option amem :=
  let hi := o + size_chunk ch in
  if existsb (covers b o hi) (writ a) && aligned ch o
  then Some (mkA ((ch, b, o, Val.load_result ch v) :: filter (off b o hi) (cells a)) (flat_map (cut b o hi) (zones a)) (writ a))
  else None.

Lemma astore_sound m a ch b o v a' : Rep m a -> astore a ch b o v = Some a' -> exists m', Mem.store ch m b o v = Some m' /\ Rep m' a'.
Proof.
  intros [C Z W] H. unfold astore in H. destruct (existsb _ _ && _) eqn:S; [|discriminate H]. injection H as <-.
  rewrite andb_true_iff in S. destruct S as [S Al]. apply existsb_exists in S as ([[b' l] h] & I & S).
  apply covers_sound in S as (-> & L1 & L2). assert (Wi := W). rewrite Forall_forall in Wi. specialize (Wi _ I). cbn in Wi.
  destruct (Mem.valid_access_store m ch b o v) as [m' St].
  { split; [|exact (aligned_sound _ _ Al)]. intros i Hi. apply Wi. lia. }
  exists m'. split; [exact St|]. split; cbn [cells zones writ].
  - constructor; [exact (Mem.load_store_same _ _ _ _ _ _ St)|]. apply Forall_forall. intros [[[ch' b'] o'] v'] F.
    apply filter_In in F as [F D]. cbn. rewrite Forall_forall in C. specialize (C _ F). cbn in C. rewrite <- C.
    apply (Mem.load_store_other _ _ _ _ _ _ St). cbn in D. rewrite !orb_true_iff, negb_true_iff, Pos.eqb_neq, !Z.leb_le in D. lia || (destruct D as [[D|D]|D]; auto).
  - apply Forall_forall. intros [[b1 l1] h1] F. apply in_flat_map in F as ([[b2 l2] h2] & F & D). rewrite Forall_forall in Z. specialize (Z _ F).
    cbn in Z |- *. intros c p P1 P2 P3. unfold cut in D. destruct (negb (Pos.eqb b2 b) || (h2 <=? o) || (o + size_chunk ch <=? l2)) eqn:N.
    + destruct D as [D|[]]. injection D as <- <- <-. rewrite <- (Z c p P1 P2 P3). apply (Mem.load_store_other _ _ _ _ _ _ St).
      rewrite !orb_true_iff, negb_true_iff, Pos.eqb_neq, !Z.leb_le in N. pose proof (size_chunk_pos c). destruct N as [[N|N]|N]; [left; exact N|right; left; lia|right; right; lia].
    + assert (Sz := size_chunk_pos c). destruct D as [D|[D|[]]]; injection D as <- <- <-; (rewrite <- (Z c p); [|lia|lia|exact P3]); apply (Mem.load_store_other _ _ _ _ _ _ St); lia.
  - revert W. apply Forall_impl. intros [[b1 l1] h1] P i Hi. eapply Mem.perm_store_1; [exact St|]. exact (P i Hi).
Qed.

Definition valid (a : amem) (b : block) (o : Z) : bool := existsb (covers b o (o + 1)) (writ a).
Lemma valid_sound m a b o : Rep m a -> valid a b o = true -> Mem.valid_pointer m b o = true.
Proof.
  intros [_ _ W] H. apply existsb_exists in H as ([[b' l] h] & I & S). apply covers_sound in S as (-> & L1 & L2).
  rewrite Forall_forall in W. apply Mem.valid_pointer_nonempty_perm. eapply Mem.perm_implies; [apply (W _ I); lia|constructor].
Qed.

Definition aloadv (a : amem) (ch : memory_chunk) (b : block) (o : ptrofs) : option val :=
  if Ptrofs.unsigned o + size_chunk ch <=? Ptrofs.modulus then aload a ch b (Ptrofs.unsigned o) else None.
Definition astorev (a : amem) (ch : memory_chunk) (b : block) (o : ptrofs) (v : val) : option amem :=
  if Ptrofs.unsigned o + size_chunk ch <=? Ptrofs.modulus then astore a ch b (Ptrofs.unsigned o) v else None.
Lemma aloadv_sound m a ch b o v : Rep m a -> aloadv a ch b o = Some v -> Mem.loadv ch m (Vptr b o) = Some v.
Proof.
  intros R H. unfold aloadv in H. destruct (_ <=? _) eqn:L; [|discriminate]. apply Z.leb_le in L.
  unfold Mem.loadv. rewrite zle_true by exact L. exact (aload_sound _ _ _ _ _ _ R H).
Qed.
Lemma astorev_sound m a ch b o v a' : Rep m a -> astorev a ch b o v = Some a' -> exists m', Mem.storev ch m (Vptr b o) v = Some m' /\ Rep m' a'.
Proof.
  intros R H. unfold astorev in H. destruct (_ <=? _) eqn:L; [|discriminate]. apply Z.leb_le in L.
  unfold Mem.storev. rewrite zle_true by exact L. exact (astore_sound _ _ _ _ _ _ _ R H).
Qed.

(** ** Operators: those that do not look at the memory, and [p == NULL] *)

Lemma empty_valid b o : Mem.valid_pointer Mem.empty b o = false.
Proof.
  destruct (Mem.valid_pointer Mem.empty b o) eqn:E; [|reflexivity]. apply Mem.valid_pointer_nonempty_perm in E.
  destruct (Mem.perm_empty _ _ _ _ E).
Qed.
Lemma empty_weak b o : Mem.weak_valid_pointer Mem.empty b o = false.
Proof. unfold Mem.weak_valid_pointer. rewrite !empty_valid. reflexivity. Qed.
Lemma inj_id v tv : v <> Vundef -> Val.inject inject_id v tv -> tv = v.
Proof. intros N I. apply val_inject_id in I. inv I; congruence. Qed.
Lemma inj_refl v : Val.inject inject_id v v.
Proof. apply val_inject_id. constructor. Qed.

Definition known (x : option val) : option val := match x with Some Vundef => None | _ => x end.
Lemma known_some x v : known x = Some v -> x = Some v /\ v <> Vundef.
Proof. destruct x as [[]|]; cbn; intros H; inv H; split; congruence. Qed.

Section Exec.
  Variable ge : genv.
  Local Notation E := empty_env.

  Definition acast (v : val) (t t' : type) : option val := known (sem_cast v t t' Mem.empty).
  Lemma acast_sound m v t t' w : acast v t t' = Some w -> sem_cast v t t' m = Some w.
  Proof.
    intros H. apply known_some in H as [H N].
    destruct (sem_cast_inj inject_id Mem.empty m) with (v1 := v) (tv1 := v) (ty1 := t) (ty := t') (v := w) as (tv & H1 & H2);
      [intros; rewrite empty_weak in *; discriminate|exact H|apply inj_refl|]. rewrite (inj_id _ _ N H2) in H1. exact H1.
  Qed.

  Definition abool (a : amem) (v : val) (t : type) : option bool :=
    match bool_val v t Mem.empty with
    | Some b => Some b
    | None => match classify_bool t, v with bool_case_l, Vptr b o => if valid a b (Ptrofs.unsigned o) then Some true else None | _, _ => None end
    end.
  Lemma abool_sound m a v t b : Rep m a -> abool a v t = Some b -> bool_val v t m = Some b.
  Proof.
    intros R H. unfold abool in H. destruct (bool_val v t Mem.empty) eqn:B.
    - injection H as ->. eapply (bool_val_inj inject_id Mem.empty m); [intros; rewrite empty_weak in *; discriminate|exact B|apply inj_refl].
    - destruct (classify_bool t) eqn:C; try discriminate. destruct v; try discriminate. destruct (valid _ _ _) eqn:V; [|discriminate].
      injection H as <-. unfold bool_val. rewrite C. unfold Mem.weak_valid_pointer. rewrite (valid_sound _ _ _ _ R V). reflexivity.
  Qed.

  Definition aun (a : amem) (op : unary_operation) (v : val) (t : type) : option val :=
    match op with
    | Onotbool => option_map (fun b => Val.of_bool (negb b)) (abool a v t)
    | _ => known (sem_unary_operation op v t Mem.empty)
    end.
  Lemma aun_sound m a op v t w : Rep m a -> aun a op v t = Some w -> sem_unary_operation op v t m = Some w.
  Proof.
    intros R H.
    assert (G : known (sem_unary_operation op v t Mem.empty) = Some w -> sem_unary_operation op v t m = Some w).
    { intros K. apply known_some in K as [K N]. destruct (sem_unary_operation_inj inject_id Mem.empty m) with (op := op) (v1 := v) (tv1 := v) (ty := t) (v := w)
        as (tv & H1 & H2); [intros; rewrite empty_weak in *; discriminate|exact K|apply inj_refl|]. rewrite (inj_id _ _ N H2) in H1. exact H1. }
    destruct op; try exact (G H). cbn in H |- *. unfold sem_notbool. destruct (abool a v t) eqn:B; [|discriminate].
    rewrite (abool_sound _ _ _ _ _ R B). exact H.
  Qed.

  Definition nullcmp (a : amem) (op : binary_operation) (v1 : val) (t1 : type) (v2 : val) (t2 : type) : option val :=
    match op, classify_cmp t1 t2, v1, v2 with
    | Oeq, cmp_case_pp, Vptr b o, Vlong n => if Int64.eq n Int64.zero && valid a b (Ptrofs.unsigned o) then Some Vfalse else None
    | One, cmp_case_pp, Vptr b o, Vlong n => if Int64.eq n Int64.zero && valid a b (Ptrofs.unsigned o) then Some Vtrue else None
    | _, cmp_case_pp, Vptr b o, Vptr b' o' =>
        if valid a b (Ptrofs.unsigned o) && valid a b' (Ptrofs.unsigned o') then
          match op with
          | Olt => if eq_block b b' then Some (Val.of_bool (Ptrofs.ltu o o')) else None
          | Oeq => Some (Val.of_bool (if eq_block b b' then Ptrofs.eq o o' else false))
          | One => Some (Val.of_bool (if eq_block b b' then negb (Ptrofs.eq o o') else true))
          | _ => None
          end
        else None
    | _, _, _, _ => None
    end.
  Definition abin (a : amem) (op : binary_operation) (v1 : val) (t1 : type) (v2 : val) (t2 : type) : option val :=
    match known (sem_binary_operation ge op v1 t1 v2 t2 Mem.empty) with
    | Some v => Some v
    | None => nullcmp a op v1 t1 v2 t2
    end.
  Lemma abin_sound m a op v1 t1 v2 t2 w : Rep m a -> abin a op v1 t1 v2 t2 = Some w -> sem_binary_operation ge op v1 t1 v2 t2 m = Some w.
  Proof.
    intros R H. unfold abin in H. destruct (known _) eqn:K.
    - injection H as ->. apply known_some in K as [K N].
      destruct (sem_binary_operation_inj inject_id Mem.empty m) with (cenv := genv_cenv ge) (op := op) (v1 := v1) (tv1 := v1) (ty1 := t1) (v2 := v2) (tv2 := v2) (ty2 := t2) (v := w)
        as (tv & H1 & H2); try (intros; rewrite ?empty_weak, ?empty_valid in *; discriminate); [exact K|apply inj_refl|apply inj_refl|].
      rewrite (inj_id _ _ N H2) in H1. exact H1.
    - unfold nullcmp in H. destruct op; try discriminate; destruct (classify_cmp t1 t2) eqn:C; try discriminate; destruct v1; try discriminate; destruct v2; try discriminate;
        try (destruct (valid _ _ _ && _) eqn:V; try discriminate; rewrite andb_true_iff in V; destruct V as [V1 V2];
             cbn [sem_binary_operation]; unfold sem_cmp, cmp_ptr; rewrite C; change Archi.ptr64 with true; cbn;
             rewrite (valid_sound _ _ _ _ R V1), (valid_sound _ _ _ _ R V2); cbn; destruct (eq_block _ _); try discriminate H; injection H as <-; reflexivity).
      all: destruct (Int64.eq _ _ && _) eqn:V; try discriminate; rewrite andb_true_iff in V; destruct V as [V1 V2]; injection H as <-;
        cbn [sem_binary_operation]; unfold sem_cmp, cmp_ptr; rewrite C; change Archi.ptr64 with true; cbn; rewrite V1, (valid_sound _ _ _ _ R V2); reflexivity.
  Qed.

  (** ** Expressions *)

  Definition aderef (a : amem) (t : type) (b : block) (o : ptrofs) (bf : bitfield) : option val :=
    match bf with
    | Full => match access_mode t with
              | By_value ch => aloadv a ch b o
              | By_reference | By_copy => Some (Vptr b o)
              | By_nothing => None
              end
    | Bits sz sg pos w =>
        match t with
        | Tint sz1 sg1 _ =>
            if intsize_eq sz1 sz && signedness_eq sg1 (if zlt w (bitsize_intsize sz) then Signed else sg) &&
               (0 <=? pos) && (0 <? w) && (w <=? bitsize_intsize sz) && (pos + w <=? bitsize_carrier sz)
            then match aloadv a (chunk_for_carrier sz) b o with Some (Vint c) => Some (Vint (bitfield_extract sz sg pos w c)) | _ => None end
            else None
        | _ => None
        end
    end.
  Lemma aderef_sound m a t b o bf v : Rep m a -> aderef a t b o bf = Some v -> deref_loc t m b o bf v.
  Proof.
    intros R H. unfold aderef in H. destruct bf as [|sz sg pos w].
    - destruct (access_mode t) as [ch| | |] eqn:A; try discriminate.
      + eapply deref_loc_value; [exact A|]. exact (aloadv_sound _ _ _ _ _ _ R H).
      + injection H as <-. apply deref_loc_reference. exact A.
      + injection H as <-. apply deref_loc_copy. exact A.
    - destruct t; try discriminate. match type of H with (if ?c then _ else _) = _ => destruct c eqn:C; [|discriminate] end.
      rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt in C. destruct C as [[[[[C1 C2] C3] C4] C5] C6].
      apply proj_sumbool_true in C1, C2. subst. destruct (aloadv _ _ _ _) as [[]|] eqn:L; try discriminate. injection H as <-.
      apply deref_loc_bitfield. constructor; auto. exact (aloadv_sound _ _ _ _ _ _ R L).
  Qed.

  (** The value of [x], and the location if it is an l-value. *)
  Fixpoint ev (a : amem) (le : temp_env) (x : expr) : option val * option (block * ptrofs * bitfield) :=
    let at_loc l := (match l with Some (b, o, bf) => aderef a (typeof x) b o bf | None => None end, l) in
    match x with
    | Econst_int n _ => (Some (Vint n), None)
    | Econst_long n _ => (Some (Vlong n), None)
    | Etempvar i _ => (le ! i, None)
    | Eaddrof y _ => (match snd (ev a le y) with Some (b, o, Full) => Some (Vptr b o) | _ => None end, None)
    | Eunop op y _ => (match fst (ev a le y) with Some v => aun a op v (typeof y) | None => None end, None)
    | Ebinop op y z _ => (match fst (ev a le y), fst (ev a le z) with Some v, Some w => abin a op v (typeof y) w (typeof z) | _, _ => None end, None)
    | Ecast y t => (match fst (ev a le y) with Some v => acast v (typeof y) t | None => None end, None)
    | Esizeof t _ => (Some (Vptrofs (Ptrofs.repr (sizeof ge t))), None)
    | Evar i _ => at_loc (match Genv.find_symbol ge i with Some b => Some (b, Ptrofs.zero, Full) | None => None end)
    | Ederef y _ => at_loc (match fst (ev a le y) with Some (Vptr b o) => Some (b, o, Full) | _ => None end)
    | Efield y f _ =>
        at_loc (match fst (ev a le y), typeof y with
                | Some (Vptr b o), Tstruct sid _ =>
                    match foff ge sid f with Some (d, bf) => Some (b, Ptrofs.add o (Ptrofs.repr d), bf) | None => None end
                | _, _ => None
                end)
    | _ => (None, None)
    end.

  Lemma ev_sound m a le : Rep m a -> forall x,
    (forall v, fst (ev a le x) = Some v -> eval_expr ge E le m x v) /\
    (forall b o bf, snd (ev a le x) = Some (b, o, bf) -> eval_lvalue ge E le m x b o bf).
  Proof.
    intros R x.
    assert (G : forall y l, (forall b o bf, l = Some (b, o, bf) -> eval_lvalue ge E le m y b o bf) ->
        (forall v, match l with Some (b, o, bf) => aderef a (typeof y) b o bf | None => None end = Some v -> eval_expr ge E le m y v) /\
        (forall b o bf, l = Some (b, o, bf) -> eval_lvalue ge E le m y b o bf)).
    { intros y l L. split; [|exact L]. intros v H. destruct l as [[[b o] bf]|]; [|discriminate].
      eapply eval_Elvalue; [exact (L _ _ _ eq_refl)|exact (aderef_sound _ _ _ _ _ _ _ R H)]. }
    induction x; cbn [ev fst snd]; try (apply G); try (split; [|discriminate]); try discriminate.
    - intros v H. injection H as <-. constructor.
    - intros v H. injection H as <-. constructor.
    - intros b o bf H. destruct (Genv.find_symbol ge i) eqn:F; [|discriminate]. injection H as <- <- <-.
      apply eval_Evar_global; [apply PTree.gempty|exact F].
    - intros v H. constructor. exact H.
    - intros b o bf H. destruct (fst (ev a le x)) as [[]|] eqn:F; try discriminate. injection H as <- <- <-. apply eval_Ederef. apply IHx. reflexivity.
    - intros v H. destruct (snd (ev a le x)) as [[[b o] [|]]|] eqn:F; try discriminate. injection H as <-. apply eval_Eaddrof. apply IHx. reflexivity.
    - intros v H. destruct (fst (ev a le x)) as [v1|] eqn:F; try discriminate. eapply eval_Eunop; [apply IHx; reflexivity|exact (aun_sound _ _ _ _ _ _ R H)].
    - intros v H. destruct (fst (ev a le x1)) as [v1|] eqn:F1; try discriminate. destruct (fst (ev a le x2)) as [v2|] eqn:F2; try discriminate.
      eapply eval_Ebinop; [apply IHx1; reflexivity|apply IHx2; reflexivity|exact (abin_sound _ _ _ _ _ _ _ _ R H)].
    - intros v H. destruct (fst (ev a le x)) as [v1|] eqn:F; try discriminate. eapply eval_Ecast; [apply IHx; reflexivity|exact (acast_sound _ _ _ _ _ H)].
    - intros b o bf H. destruct (fst (ev a le x)) as [[]|] eqn:F; try discriminate. destruct (typeof x) eqn:T; try discriminate.
      unfold foff in H. destruct ((genv_cenv ge) ! i1) as [co|] eqn:Co; [|discriminate]. destruct (co_su co) eqn:Su; [|discriminate].
      destruct (field_offset ge i (co_members co)) as [[d bf']|] eqn:Fo; [|discriminate]. injection H as <- <- <-.
      eapply eval_Efield_struct; [apply IHx; reflexivity|exact T|exact Co|exact Fo].
    - intros v H. injection H as <-. constructor.
  Qed.

  Fixpoint evs (a : amem) (le : temp_env) (al : list expr) (tl : list type) : option (list val) :=
    match al, tl with
    | [], [] => Some []
    | x :: al, t :: tl =>
        match fst (ev a le x), evs a le al tl with
        | Some v, Some vl => match acast v (typeof x) t with Some w => Some (w :: vl) | None => None end
        | _, _ => None
        end
    | _, _ => None
    end.
  Lemma evs_sound m a le : Rep m a -> forall al tl vl, evs a le al tl = Some vl -> eval_exprlist ge E le m al tl vl.
  Proof.
    intros R. induction al; intros [|t tl] vl H; cbn in H; try discriminate; [injection H as <-; constructor|].
    destruct (fst _) eqn:F; [|discriminate]. destruct (evs _ _ _ _) eqn:G; [|discriminate]. destruct (acast _ _ _) eqn:C; [|discriminate]. injection H as <-.
    econstructor; [apply (proj1 (ev_sound _ _ le R a0)); exact F|exact (acast_sound _ _ _ _ _ C)|apply IHal; exact G].
  Qed.

  Definition aassign (a : amem) (t : type) (b : block) (o : ptrofs) (bf : bitfield) (v : val) : option amem :=
    match bf with
    | Full => match access_mode t with By_value ch => astorev a ch b o v | _ => None end
    | Bits sz sg pos w =>
        match t, v with
        | Tint sz1 sg1 _, Vint n =>
            if intsize_eq sz1 sz && signedness_eq sg1 (if zlt w (bitsize_intsize sz) then Signed else sg) &&
               (0 <=? pos) && (0 <? w) && (w <=? bitsize_intsize sz) && (pos + w <=? bitsize_carrier sz)
            then match aloadv a (chunk_for_carrier sz) b o with
                 | Some (Vint c) => astorev a (chunk_for_carrier sz) b o (Vint (Int.bitfield_insert (first_bit sz pos w) w c n))
                 | _ => None end
            else None
        | _, _ => None
        end
    end.
  Lemma aassign_sound m a t b o bf v a' : Rep m a -> aassign a t b o bf v = Some a' -> exists m', assign_loc ge t m b o bf v m' /\ Rep m' a'.
  Proof.
    intros R H. unfold aassign in H. destruct bf as [|sz sg pos w].
    - destruct (access_mode t) as [ch| | |] eqn:A; try discriminate. destruct (astorev_sound _ _ _ _ _ _ _ R H) as (m' & S & R'). exists m'. split; [|exact R'].
      eapply assign_loc_value; [exact A|]. exact S.
    - destruct t; try discriminate. destruct v; try discriminate. match type of H with (if ?c then _ else _) = _ => destruct c eqn:C; [|discriminate] end.
      rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt in C. destruct C as [[[[[C1 C2] C3] C4] C5] C6].
      apply proj_sumbool_true in C1, C2. subst. destruct (aloadv _ _ _ _) as [[]|] eqn:L; try discriminate.
      destruct (astorev_sound _ _ _ _ _ _ _ R H) as (m' & S & R'). exists m'. split; [|exact R'].
      eapply assign_loc_bitfield. econstructor; auto; [exact (aloadv_sound _ _ _ _ _ _ R L)|exact S].
  Qed.

  (** ** Statements *)

  Inductive out : Type := Norm (le : temp_env) (a : amem) | Ret (v : val) (a : amem) | Brk (le : temp_env) (a : amem) | Cnt (le : temp_env) (a : amem).

  Definition enter (f : function) (args : list val) : option temp_env :=
    match fn_vars f with
    | [] => if list_norepet_dec ident_eq (var_names (fn_params f)) then
              if list_disjoint_dec ident_eq (var_names (fn_params f)) (var_names (fn_temps f)) then
                bind_parameter_temps (fn_params f) args (create_undef_temps (fn_temps f))
              else None
            else None
    | _ => None
    end.
  Lemma enter_sound f args le m : enter f args = Some le -> fn_vars f = [] /\ function_entry2 ge f args m E le m.
  Proof.
    unfold enter. destruct (fn_vars f) eqn:V; [|discriminate]. do 2 (destruct (_ : {_} + {_}); [|discriminate]). intros H. split; [reflexivity|].
    constructor; rewrite ?V; auto; constructor.
  Qed.

  Fixpoint exec (n : nat) (f : function) (s : statement) (le : temp_env) (a : amem) : option out :=
    match n with
    | O => None
    | S n =>
        match s with
        | Sskip => Some (Norm le a)
        | Sset i x => match fst (ev a le x) with Some v => Some (Norm (PTree.set i v le) a) | None => None end
        | Sassign x y =>
            match snd (ev a le x), fst (ev a le y) with
            | Some (b, o, bf), Some v =>
                match acast v (typeof y) (typeof x) with
                | Some w => match aassign a (typeof x) b o bf w with Some a' => Some (Norm le a') | None => None end
                | None => None
                end
            | _, _ => None
            end
        | Ssequence s1 s2 => match exec n f s1 le a with Some (Norm le' a') => exec n f s2 le' a' | r => r end
        | Sifthenelse x s1 s2 =>
            match fst (ev a le x) with
            | Some v => match abool a v (typeof x) with Some b => exec n f (if b then s1 else s2) le a | None => None end
            | None => None
            end
        | Sreturn None => Some (Ret Vundef a)
        | Sbreak => Some (Brk le a)
        | Scontinue => Some (Cnt le a)
        | Sloop s1 s2 =>
            match exec n f s1 le a with
            | Some (Norm le' a') | Some (Cnt le' a') => match exec n f s2 le' a' with Some (Norm le2 a2) => exec n f (Sloop s1 s2) le2 a2 | _ => None end
            | Some (Brk le' a') => Some (Norm le' a')
            | r => r
            end
        | Sreturn (Some x) =>
            match fst (ev a le x) with
            | Some v => match acast v (typeof x) (fn_return f) with Some w => Some (Ret w a) | None => None end
            | None => None
            end
        | Scall i x al =>
            match fst (ev a le x), classify_fun (typeof x) with
            | Some (Vptr b o), fun_case_f tl tr cc =>
                match evs a le al tl, Genv.find_funct ge (Vptr b o) with
                | Some vl, Some (Internal g) =>
                    if type_eq (type_of_function g) (Tfunction tl tr cc) then
                      match enter g vl with
                      | Some le1 =>
                          match exec n g (fn_body g) le1 a with
                          | Some (Ret v a') => Some (Norm (set_opttemp i v le) a')
                          | Some (Norm _ a') => Some (Norm (set_opttemp i Vundef le) a')
                          | _ => None
                          end
                      | None => None
                      end
                    else None
                | _, _ => None
                end
            | _, _ => None
            end
        | _ => None
        end
    end.

  Definition after (f : function) (k : cont) (o : out) (m' : mem) : state :=
    match o with
    | Norm le' _ => State f Sskip k E le' m'
    | Ret v _ => Returnstate v (call_cont k) m'
    | Brk le' _ => State f Sbreak k E le' m'
    | Cnt le' _ => State f Scontinue k E le' m'
    end.
  Definition amem_of (o : out) : amem := match o with Norm _ a | Ret _ a | Brk _ a | Cnt _ a => a end.

  Local Notation steps := (star step2 ge).
  Lemma one_then s1 s2 s3 : step2 ge s1 E0 s2 -> steps s2 E0 s3 -> steps s1 E0 s3.
  Proof. intros A B. eapply star_step; [exact A|exact B|reflexivity]. Qed.
  Lemma both s1 s2 s3 : steps s1 E0 s2 -> steps s2 E0 s3 -> steps s1 E0 s3.
  Proof. intros A B. eapply star_trans; [exact A|exact B|reflexivity]. Qed.

  Theorem exec_sound n : forall f s le a o m k, fn_vars f = [] -> Rep m a -> exec n f s le a = Some o ->
    exists m', Rep m' (amem_of o) /\ steps (State f s k E le m) E0 (after f k o m').
  Proof.
    induction n; intros f s le a o m k V R H; [discriminate|]. cbn [exec] in H. destruct s; try discriminate.
    - injection H as <-. exists m. split; [exact R|]. apply star_refl.
    - destruct (snd _) as [[[b ofs] bf]|] eqn:L; [|discriminate]. destruct (fst _) as [v|] eqn:X; [|discriminate].
      destruct (acast _ _ _) as [w|] eqn:C; [|discriminate]. destruct (aassign _ _ _ _ _ _) as [a'|] eqn:S; [|discriminate]. injection H as <-.
      destruct (aassign_sound _ _ _ _ _ _ _ _ R S) as (m' & S' & R'). exists m'. split; [exact R'|]. apply star_one.
      eapply step_assign; [exact (proj2 (ev_sound _ _ _ R _) _ _ _ L)|exact (proj1 (ev_sound _ _ _ R _) _ X)|exact (acast_sound _ _ _ _ _ C)|exact S'].
    - destruct (fst _) as [v|] eqn:X; [|discriminate]. injection H as <-. exists m. split; [exact R|]. apply star_one.
      apply step_set. exact (proj1 (ev_sound _ _ _ R _) _ X).
    - rename o0 into i. destruct (fst _) as [[]|] eqn:X; try discriminate. destruct (classify_fun _) as [tl tr cc|] eqn:Cf; [|discriminate].
      destruct (evs _ _ _ _) as [vl|] eqn:Xs; [|discriminate]. destruct (Genv.find_funct ge _) as [[g|]|] eqn:Ff; try discriminate.
      destruct (type_eq _ _) as [T|]; [|discriminate]. destruct (enter g vl) as [le1|] eqn:En; [|discriminate].
      destruct (enter_sound _ _ _ m En) as [Vg Eg].
      destruct (exec n g (fn_body g) le1 a) as [r|] eqn:B; [|discriminate].
      destruct (IHn _ _ _ _ _ m (Kcall i f E le k) Vg R B) as (m' & R' & St).
      assert (Go : steps (State f (Scall i e l) k E le m) E0 (after g (Kcall i f E le k) r m')).
      { eapply one_then; [eapply step_call; [exact Cf|exact (proj1 (ev_sound _ _ _ R _) _ X)|exact (evs_sound _ _ _ R _ _ _ Xs)|exact Ff|exact T]|].
        eapply one_then; [apply step_internal_function; exact Eg|]. exact St. }
      destruct r as [le' a'|v a'|le' a'|le' a']; try discriminate; injection H as <-; exists m'; (split; [exact R'|]); eapply both; try exact Go; cbn [after].
      + eapply one_then; [eapply step_skip_call; [exact Logic.I|reflexivity]|]. apply star_one. apply step_returnstate.
      + cbn [call_cont]. apply star_one. apply step_returnstate.
    - destruct (exec n f s1 le a) as [r|] eqn:X; [|discriminate]. destruct (IHn _ _ _ _ _ m (Kseq s2 k) V R X) as (m1 & R1 & S1).
      destruct r as [le' a'|v a'|le' a'|le' a'].
      + destruct (IHn _ _ _ _ _ m1 k V R1 H) as (m2 & R2 & S2). exists m2. split; [exact R2|]. eapply one_then; [apply step_seq|].
        eapply both; [exact S1|]. eapply one_then; [apply step_skip_seq|exact S2].
      + injection H as <-. exists m1. split; [exact R1|]. eapply one_then; [apply step_seq|exact S1].
      + injection H as <-. exists m1. split; [exact R1|]. eapply one_then; [apply step_seq|]. eapply both; [exact S1|]. apply star_one. apply step_break_seq.
      + injection H as <-. exists m1. split; [exact R1|]. eapply one_then; [apply step_seq|]. eapply both; [exact S1|]. apply star_one. apply step_continue_seq.
    - destruct (fst _) as [v|] eqn:X; [|discriminate]. destruct (abool _ _ _) as [b|] eqn:B; [|discriminate].
      destruct (IHn _ _ _ _ _ m k V R H) as (m' & R' & S). exists m'. split; [exact R'|].
      eapply one_then; [eapply step_ifthenelse; [exact (proj1 (ev_sound _ _ _ R _) _ X)|exact (abool_sound _ _ _ _ _ R B)]|exact S].
    - destruct (exec n f s1 le a) as [r|] eqn:X; [|discriminate]. destruct (IHn _ _ _ _ _ m (Kloop1 s1 s2 k) V R X) as (m1 & R1 & S1).
      assert (Go : forall le' a', Rep m1 a' -> steps (State f s1 (Kloop1 s1 s2 k) E le m) E0 (State f s2 (Kloop2 s1 s2 k) E le' m1) ->
        match exec n f s2 le' a' with Some (Norm le2 a2) => exec n f (Sloop s1 s2) le2 a2 | _ => None end = Some o ->
        exists m', Rep m' (amem_of o) /\ steps (State f (Sloop s1 s2) k E le m) E0 (after f k o m')).
      { intros le' a' R' St H'. destruct (exec n f s2 le' a') as [[le2 a2| | |]|] eqn:X2; try discriminate.
        destruct (IHn _ _ _ _ _ m1 (Kloop2 s1 s2 k) V R' X2) as (m2 & R2 & S2). destruct (IHn _ _ _ _ _ m2 k V R2 H') as (m3 & R3 & S3).
        exists m3. split; [exact R3|]. eapply one_then; [apply step_loop|]. eapply both; [exact St|]. eapply both; [exact S2|]. eapply one_then; [apply step_skip_loop2|exact S3]. }
      destruct r as [le' a'|v a'|le' a'|le' a'].
      + apply (Go le' a' R1); [|exact H]. eapply both; [exact S1|]. apply star_one. apply step_skip_or_continue_loop1. left. reflexivity.
      + injection H as <-. exists m1. split; [exact R1|]. eapply one_then; [apply step_loop|exact S1].
      + injection H as <-. exists m1. split; [exact R1|]. eapply one_then; [apply step_loop|]. eapply both; [exact S1|]. apply star_one. apply step_break_loop1.
      + apply (Go le' a' R1); [|exact H]. eapply both; [exact S1|]. apply star_one. apply step_skip_or_continue_loop1. right. reflexivity.
    - injection H as <-. exists m. split; [exact R|]. apply star_refl.
    - injection H as <-. exists m. split; [exact R|]. apply star_refl.
    - destruct o0 as [x|]; [|injection H as <-; exists m; split; [exact R|]; apply star_one; apply step_return_0; reflexivity]. destruct (fst _) as [v|] eqn:X; [|discriminate]. destruct (acast _ _ _) as [w|] eqn:C; [|discriminate]. injection H as <-.
      exists m. split; [exact R|]. apply star_one. eapply step_return_1; [exact (proj1 (ev_sound _ _ _ R _) _ X)|exact (acast_sound _ _ _ _ _ C)|reflexivity].
  Qed.

  Lemma star_ret s v m : steps s E0 (Returnstate v Kstop m) -> ret_to ge Kstop s v m.
  Proof.
    intros H. remember (Returnstate v Kstop m) as s' eqn:Q. induction H; subst; [apply RT_here|]. eapply RT_step; [|exact H|auto].
    intros v' m' ->. unfold step2 in H. inv H.
  Qed.

  Definition run (n : nat) (f : function) (args : list val) (a : amem) : option (val * amem) :=
    match enter f args with
    | Some le => match exec n f (fn_body f) le a with Some (Ret v a') => Some (v, a') | _ => None end
    | None => None
    end.
  Theorem run_returns n f args a m v a' : Rep m a -> run n f args a = Some (v, a') ->
    exists m', Rep m' a' /\ returns ge (Internal f) args m v m'.
  Proof.
    intros R H. unfold run in H. destruct (enter f args) as [le|] eqn:En; [|discriminate]. destruct (enter_sound _ _ _ m En) as [V Ef].
    destruct (exec _ _ _ _ _) as [[|v1 a1| |]|] eqn:X; try discriminate. injection H as -> ->.
    destruct (exec_sound _ _ _ _ _ _ m Kstop V R X) as (m' & R' & S). exists m'. split; [exact R'|]. exists Kstop. split; [exact Logic.I|].
    apply star_ret. eapply one_then; [apply step_internal_function; exact Ef|exact S].
  Qed.
End Exec.
