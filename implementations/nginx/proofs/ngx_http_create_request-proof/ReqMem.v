(** * Fields of a struct behind a pointer, and what an allocator owes

    Two parts, used by [InitRun]:

    - [lvp]: the C l-value [x->f], [x->f.g] of a temporary [x] is a constant
      offset from the pointer in [x] ([lvp_sound], [lvp_eval]);
    - [region] and [Facts]: what is known of the loads inside one region of
      memory, through a store in the region ([facts_same], [facts_bits]) or
      in another one ([facts_other]);
    - [Alloc] (IV224): the contract of [ngx_create_pool], [ngx_palloc] and
      [ngx_pcalloc].  It says of a region what an allocator says: it is
      new, aligned, inside the address space and, for [ngx_pcalloc], every
      byte of it is zero.  It names no struct and no field. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight.
From NginxFV Require Import RunTo.
Import ListNotations.
Local Open Scope Z_scope.

(** ** L-values *)

Section Path.
  Variable ge : genv.

  Definition foff (sid f : ident) : option (Z * bitfield) :=
    match (genv_cenv ge) ! sid with
    | Some co => match co_su co, field_offset ge f (co_members co) with Struct, Errors.OK r => Some r | _, _ => None end
    | None => None
    end.

  (** [a] is [x->f...]: the temporary, the offset, the bits. *)
  Fixpoint lvp (a : expr) : option (ident * Z * bitfield) :=
    match a with
    | Ederef (Etempvar x _) _ => Some (x, 0, Full)
    | Efield a' f _ =>
        match typeof a', lvp a' with
        | Tstruct sid _, Some (x, d, Full) => match foff sid f with Some (d', bf) => Some (x, d + d', bf) | None => None end
        | _, _ => None
        end
    | _ => None
    end.

  Lemma add_repr o d d' : Ptrofs.add (Ptrofs.add o (Ptrofs.repr d)) (Ptrofs.repr d') = Ptrofs.add o (Ptrofs.repr (d + d')).
  Proof.
    rewrite Ptrofs.add_assoc. f_equal. unfold Ptrofs.add. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
  Qed.

  Lemma lvp_sound e le m b o : forall a x d bf, lvp a = Some (x, d, bf) -> le ! x = Some (Vptr b o) ->
    forall b' o' bf', eval_lvalue ge e le m a b' o' bf' -> b' = b /\ o' = Ptrofs.add o (Ptrofs.repr d) /\ bf' = bf.
  Proof.
    induction a; intros x d bf L X b' o' bf' H; cbn [lvp] in L; try discriminate.
    - destruct a; try discriminate. injection L as <- <- <-. inv H.
      match goal with H : eval_expr _ _ _ _ _ _ |- _ => inv H; [|match goal with K : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K end] end.
      rewrite X in *. match goal with H : Some _ = Some _ |- _ => injection H as <- <- end. rewrite Ptrofs.add_zero. auto.
    - destruct (typeof a) eqn:Ta; try discriminate. destruct (lvp a) as [[[x1 d1] [|]]|] eqn:La; try discriminate.
      unfold foff in L. destruct ((genv_cenv ge) ! i0) as [co|] eqn:Co; [|discriminate]. destruct (co_su co) eqn:Su; [|discriminate].
      destruct (field_offset ge i (co_members co)) as [[d2 bf2]|] eqn:Fo; [|discriminate]. injection L as <- <- <-.
      assert (Q : forall l ofs, eval_expr ge e le m a (Vptr l ofs) -> l = b /\ ofs = Ptrofs.add o (Ptrofs.repr d1)).
      { intros l ofs Ev. inv Ev; try (cbn in La; discriminate La).
        match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (IHa _ _ _ eq_refl X _ _ _ H) as (-> & -> & ->) end.
        match goal with H : deref_loc _ _ _ _ _ _ |- _ => rewrite Ta in H; inv H; cbn in *; try discriminate end. auto. }
      inversion H; subst.
      + match goal with H : eval_expr _ _ _ _ a _ |- _ => destruct (Q _ _ H) as (-> & ->) end.
        match goal with T : typeof a = Tstruct ?id ?att, C : (genv_cenv ge) ! ?id = Some ?c, F : field_offset _ _ (co_members ?c) = _ |- _ =>
          rewrite Ta in T; injection T as <- <-; rewrite Co in C; injection C as <-; rewrite Fo in F; injection F as <- <- end.
        rewrite add_repr. auto.
      + congruence.
  Qed.

  Lemma lvp_eval e le m b o : forall a x d bf, lvp a = Some (x, d, bf) -> le ! x = Some (Vptr b o) ->
    eval_lvalue ge e le m a b (Ptrofs.add o (Ptrofs.repr d)) bf.
  Proof.
    induction a; intros x d bf L X; cbn [lvp] in L; try discriminate.
    - destruct a; try discriminate. injection L as <- <- <-. rewrite Ptrofs.add_zero. apply eval_Ederef, eval_Etempvar. exact X.
    - destruct (typeof a) eqn:Ta; try discriminate. destruct (lvp a) as [[[x1 d1] [|]]|]; try discriminate.
      unfold foff in L. destruct ((genv_cenv ge) ! i0) as [co|] eqn:Co; [|discriminate]. destruct (co_su co) eqn:Su; [|discriminate].
      destruct (field_offset ge i (co_members co)) as [[d2 bf2]|] eqn:Fo; [|discriminate]. injection L as <- <- <-.
      rewrite <- add_repr. eapply eval_Efield_struct; [|exact Ta|exact Co|exact Fo].
      eapply eval_Elvalue; [exact (IHa _ _ _ eq_refl X)|]. rewrite Ta. apply deref_loc_copy. reflexivity.
  Qed.
End Path.

(** ** Regions *)

(** Block, first byte, number of bytes. *)
Definition region : Type := (block * Z * Z)%type.
Definition inr (x : region) (b : block) (z : Z) : Prop := let '(b', lo, n) := x in b = b' /\ lo <= z < lo + n.
Definition apart (x y : region) : Prop := forall b z, inr x b z -> inr y b z -> False.

Lemma apart_sym x y : apart x y -> apart y x.
Proof. intros A b z X Y. exact (A b z Y X). Qed.

(** The [n] bytes at a pointer. *)
Definition rg (v : val) (n : Z) : region := match v with Vptr b o => (b, Ptrofs.unsigned o, n) | _ => (1%positive, 0, 0) end.
Definition fits_in (v : val) (n : Z) : Prop := match v with Vptr b o => Ptrofs.unsigned o + n <= Ptrofs.max_unsigned | _ => False end.

(** ** The allocator *)

(** [keeps own m m']: a region of the caller is still the caller's, with
    the same bytes. *)
Definition keeps (own : mem -> region -> Prop) (m m' : mem) : Prop :=
  forall x, own m x -> own m' x /\ Mem.unchanged_on (inr x) m m'.

(** The calls of [fd] that return. *)
Definition returns (ge : genv) (fd : fundef) (args : list val) (m : mem) (v : val) (m' : mem) : Prop :=
  exists K, is_call_cont K /\ ret_to ge K (Callstate fd args K m) v m'.
(** One such call, with the states [l] that it goes through. *)
Definition execution (ge : genv) (fd : fundef) (args : list val) (m : mem) (l : list state) (v : val) (m' : mem) : Prop :=
  exists K, is_call_cont K /\ trail ge K (Callstate fd args K m) l v m'.
Lemma returns_execution ge fd args m v m' : returns ge fd args m v m' <-> exists l, execution ge fd args m l v m'.
Proof. split; [intros (K & C & l & R); exists l, K; auto|intros (l & K & C & R); exists K; split; [exact C|exists l; exact R]]. Qed.

Record Alloc (ge : genv) (create palloc pcalloc : fundef) : Type := mkAlloc {
  (** [ready m]: the memory from which the system's allocator serves is
      in order; [own m x]: the region [x] belongs to the callers, not to the
      allocator; [pool m p]: [p] is a pool in use. *)
  ready : mem -> Prop;
  own : mem -> region -> Prop;
  pool : mem -> val -> Prop;
  (** A caller that writes inside a region of its own disturbs neither. *)
  al_own_store m x y ch b z v m' : own m x -> own m y -> (forall i, z <= i < z + size_chunk ch -> inr y b i) ->
    Mem.store ch m b z v = Some m' -> own m' x;
  al_pool_store m p y ch b z v m' : pool m p -> own m y -> (forall i, z <= i < z + size_chunk ch -> inr y b i) ->
    Mem.store ch m b z v = Some m' -> pool m' p;
  al_ready_store m y ch b z v m' : ready m -> own m y -> (forall i, z <= i < z + size_chunk ch -> inr y b i) ->
    Mem.store ch m b z v = Some m' -> ready m';
  al_create args m v m' : ready m -> returns ge create args m v m' -> keeps own m m' /\ (v = Vnullptr \/ pool m' v);
  al_palloc p n m v m' : pool m p -> returns ge palloc [p; Vlong n] m v m' ->
    keeps own m m' /\ pool m' p /\
    (v = Vnullptr \/ exists b o, v = Vptr b o /\ Ptrofs.unsigned o + Int64.unsigned n <= Ptrofs.max_unsigned /\
       own m' (b, Ptrofs.unsigned o, Int64.unsigned n) /\
       (forall x, own m x -> apart x (b, Ptrofs.unsigned o, Int64.unsigned n)));
  al_pcalloc p n m v m' : pool m p -> returns ge pcalloc [p; Vlong n] m v m' ->
    keeps own m m' /\ pool m' p /\
    (v = Vnullptr \/ exists b o, v = Vptr b o /\ (8 | Ptrofs.unsigned o) /\ Ptrofs.unsigned o + Int64.unsigned n <= Ptrofs.max_unsigned /\
       own m' (b, Ptrofs.unsigned o, Int64.unsigned n) /\
       (forall x, own m x -> apart x (b, Ptrofs.unsigned o, Int64.unsigned n)) /\
       (forall i, 0 <= i < Int64.unsigned n -> Mem.loadbytes m' b (Ptrofs.unsigned o + i) 1 = Some [Byte Byte.zero])) }.

(** ** Loads in a region *)

(** Offset, chunk, what the value satisfies. *)
Definition fact : Type := (Z * memory_chunk * (val -> Prop))%type.
Definition holds (m : mem) (x : region) (f : fact) : Prop :=
  let '(b, lo, n) := x in let '(d, ch, P) := f in
  0 <= d /\ d + size_chunk ch <= n /\ exists v, Mem.load ch m b (lo + d) = Some v /\ P v.
Definition Facts (m : mem) (x : region) (L : list fact) : Prop := Forall (holds m x) L.

(** The facts that a store of [ch0] at [d0] does not touch. *)
Definition clear_of (d0 : Z) (ch0 : memory_chunk) (f : fact) : bool :=
  let '(d, ch, _) := f in (d + size_chunk ch <=? d0) || (d0 + size_chunk ch0 <=? d).
Definition drop (d0 : Z) (ch0 : memory_chunk) (L : list fact) : list fact := filter (clear_of d0 ch0) L.

Lemma facts_unch m m' x L : Mem.unchanged_on (inr x) m m' -> Facts m x L -> Facts m' x L.
Proof.
  intros U. unfold Facts. apply Forall_impl. intros [[d ch] P]. destruct x as [[b lo] n]. cbn. intros (D0 & D1 & v & Ld & Pv).
  split; [exact D0|]. split; [exact D1|]. exists v. split; [|exact Pv]. eapply Mem.load_unchanged_on; [exact U| |exact Ld].
  intros i Hi. cbn. lia.
Qed.

Lemma facts_other m m' x y ch b z v L : apart x y -> (forall i, z <= i < z + size_chunk ch -> inr y b i) ->
  Mem.store ch m b z v = Some m' -> Facts m x L -> Facts m' x L.
Proof.
  intros A I S. apply facts_unch. eapply Mem.store_unchanged_on; [exact S|]. intros i Hi C. exact (A _ _ C (I i Hi)).
Qed.

Lemma facts_same m m' b lo n ch d v L : Mem.store ch m b (lo + d) v = Some m' -> Facts m (b, lo, n) L -> Facts m' (b, lo, n) (drop d ch L).
Proof.
  intros S H. unfold Facts, drop in *. rewrite Forall_forall in *. intros f I. apply filter_In in I. destruct I as [I C]. specialize (H f I).
  destruct f as [[d1 ch1] P]. cbn in *. destruct H as (D0 & D1 & w & Ld & Pw). split; [exact D0|]. split; [exact D1|]. exists w. split; [|exact Pw].
  rewrite <- Ld. apply (Mem.load_store_other _ _ _ _ _ _ S). apply Bool.orb_true_iff in C. rewrite !Z.leb_le in C. right. lia.
Qed.

Lemma facts_new m m' b lo n ch d v L (P : val -> Prop) : 0 <= d -> d + size_chunk ch <= n -> P (Val.load_result ch v) ->
  Mem.store ch m b (lo + d) v = Some m' -> Facts m (b, lo, n) L -> Facts m' (b, lo, n) ((d, ch, P) :: drop d ch L).
Proof.
  intros D0 D1 Pv S H. constructor; [|exact (facts_same _ _ _ _ _ _ _ _ _ S H)]. cbn. split; [exact D0|]. split; [exact D1|].
  exists (Val.load_result ch v). split; [exact (Mem.load_store_same _ _ _ _ _ _ S)|exact Pv].
Qed.

(** A zeroed region. *)
Lemma zeros m b lo n : (forall i, 0 <= i < n -> Mem.loadbytes m b (lo + i) 1 = Some [Byte Byte.zero]) ->
  forall k d, 0 <= d -> d + Z.of_nat k <= n -> Mem.loadbytes m b (lo + d) (Z.of_nat k) = Some (repeat (Byte Byte.zero) k).
Proof.
  intros H. induction k as [|k IH]; intros d D0 D1.
  - apply Mem.loadbytes_empty. lia.
  - replace (Z.of_nat (S k)) with (1 + Z.of_nat k) by lia. change (repeat (Byte Byte.zero) (S k)) with ([Byte Byte.zero] ++ repeat (Byte Byte.zero) k).
    apply Mem.loadbytes_concat; [apply H; lia| |lia|lia]. rewrite <- Z.add_assoc. apply IH; lia.
Qed.
Definition zval (ch : memory_chunk) : val := decode_val ch (repeat (Byte Byte.zero) (size_chunk_nat ch)).
Lemma facts_zero m b lo n L : (8 | lo) -> (forall i, 0 <= i < n -> Mem.loadbytes m b (lo + i) 1 = Some [Byte Byte.zero]) ->
  Forall (fun f : fact => let '(d, ch, P) := f in 0 <= d /\ d + size_chunk ch <= n /\ (align_chunk ch | d) /\ (align_chunk ch | 8) /\ P (zval ch)) L ->
  Facts m (b, lo, n) L.
Proof.
  intros A Z. unfold Facts. apply Forall_impl. intros [[d ch] P] (D0 & D1 & D2 & D3 & Pz). cbn. split; [exact D0|]. split; [exact D1|]. exists (zval ch). split; [|exact Pz].
  apply Mem.loadbytes_load.
  - rewrite size_chunk_conv in *. apply (zeros _ _ _ _ Z); assumption.
  - apply Z.divide_add_r; [eapply Z.divide_trans; eassumption|exact D2].
Qed.

(** ** Bits *)

(** The one-bit fields at [ps] of a 32-bit unit are 0. *)
Definition bits0 (ps : list Z) (v : val) : Prop :=
  exists c, v = Vint c /\ Forall (fun p => 0 <= p < 32 /\ Int.testbit c p = false) ps.

Lemma bits0_insert ps p w c n : 0 <= p -> 0 < w -> p + w <= 32 -> Forall (fun q => q < p \/ p + w <= q) ps ->
  bits0 ps (Vint c) -> bits0 ps (Vint (Int.bitfield_insert p w c n)).
Proof.
  intros P W PW D (c' & E & H). injection E as <-. eexists. split; [reflexivity|]. rewrite Forall_forall in *. intros q I. specialize (H q I). specialize (D q I).
  destruct H as [R B]. split; [exact R|]. change 32 with Int.zwordsize in R, PW. rewrite Int.bits_bitfield_insert by lia.
  destruct (zle p q), (zlt q (p + w)); cbn; try exact B; lia.
Qed.

Lemma facts_bits m m' b lo n d p w c nw ps L1 L2 : 0 <= p -> 0 < w -> p + w <= 32 -> Forall (fun q => q < p \/ p + w <= q) ps ->
  Mem.load Mint32 m b (lo + d) = Some (Vint c) ->
  Mem.store Mint32 m b (lo + d) (Vint (Int.bitfield_insert p w c nw)) = Some m' ->
  forallb (clear_of d Mint32) (L1 ++ L2) = true ->
  Facts m (b, lo, n) (L1 ++ (d, Mint32, bits0 ps) :: L2) -> Facts m' (b, lo, n) (L1 ++ (d, Mint32, bits0 ps) :: L2).
Proof.
  intros P W PW D Ld S C H.
  assert (H0 : Facts m (b, lo, n) (L1 ++ L2)) by (unfold Facts in *; rewrite Forall_app in *; destruct H as [H1 H2]; inv H2; auto).
  assert (H1 : holds m (b, lo, n) (d, Mint32, bits0 ps)) by (unfold Facts in H; rewrite Forall_app in H; destruct H as [_ H2]; inv H2; auto).
  apply (facts_same _ _ _ _ _ _ _ _ _ S) in H0.
  assert (E : drop d Mint32 (L1 ++ L2) = L1 ++ L2).
  { unfold drop. clear -C. induction (L1 ++ L2) as [|f L IH]; [reflexivity|]. cbn in *. apply andb_prop in C. destruct C as [-> C]. rewrite (IH C). reflexivity. }
  rewrite E in H0. unfold Facts in *. rewrite Forall_app in *. destruct H0 as [H0 H2]. split; [exact H0|]. constructor; [|exact H2].
  cbn in H1 |- *. destruct H1 as (D0 & D1 & v & Ld' & B). split; [exact D0|]. split; [exact D1|].
  eexists. split; [exact (Mem.load_store_same _ _ _ _ _ _ S)|]. rewrite Ld in Ld'. injection Ld' as <-. cbn. apply bits0_insert; assumption.
Qed.

Lemma bits0_extract ps v p w : bits0 ps v -> 0 <= p -> 0 < w -> p + w <= 32 -> (forall i, p <= i < p + w -> In i ps) ->
  exists c, v = Vint c /\ Int.unsigned_bitfield_extract p w c = Int.zero.
Proof.
  intros (c & -> & H) P W PW I. exists c. split; [reflexivity|]. rewrite Forall_forall in H. change 32 with Int.zwordsize in PW.
  apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_unsigned_bitfield_extract, Int.bits_zero by lia.
  destruct (zlt i w) as [L|L]; [|reflexivity]. apply H, I. lia.
Qed.
