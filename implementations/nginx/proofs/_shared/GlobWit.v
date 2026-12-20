(** * CL2-03: witnesses that the global part of a contract is satisfiable

    The global part of a precondition (what it holds at [gv i] for global
    identifiers [i]) is satisfiable when the initial values of the linked
    program's global variables give it: [globvars2pred gv vars], the
    resource VST's program-level rule ([semax_prog]) hands to [main], with
    [vars] the linked program's variables (CL2-02), entails it.  Each
    witness is stated as a [semax] of [Sskip] from
    [globvars2pred gv vars] to the global part (times [TT]): VST's own
    [process_globals] turns the initial data into [data_at]s, and these
    lemmas match them with the contract's predicates.  Two definitions
    of one global with different contents (the UL06 clash) cannot pass:
    the initial state holds each variable once, with its own data.

    [vars_of]: the variables of a program; [str_cstring]: an initialised
    [char] array is the [cstring] of its bytes; [data_at_val_eq];
    [four_ptrs]: four initialised pointers are a 4-element array. *)

Require Import VST.floyd.proofauto.

Definition vars_of (q : AST.program (Ctypes.fundef function) type) : list (ident * globvar type) :=
  List.fold_right (fun d acc => match d with (i, Gvar v) => (i, v) :: acc | _ => acc end) nil (AST.prog_defs q).

Lemma four_ptrs {cs : compspecs} sh (p a b c d : val) :
  headptr p ->
  mapsto sh (tptr tschar) (offset_val 24 p) d * mapsto sh (tptr tschar) (offset_val 16 p) c *
  mapsto sh (tptr tschar) (offset_val 8 p) b * mapsto sh (tptr tschar) p a
  |-- data_at sh (tarray (tptr tschar) 4) [a; b; c; d] p.
Proof.
  intros Hp.
  assert (FC : field_compatible (tarray (tptr tschar) 4) [] p)
    by (apply headptr_field_compatible; auto; [reflexivity | simpl; rep_lia |
        apply align_compatible_rec_Tarray; intros; eapply align_compatible_rec_by_value; [reflexivity|];
        simpl; apply Z.divide_mul_l; exists 1; reflexivity]).
  assert_PROP (tc_val' (tptr tschar) a /\ tc_val' (tptr tschar) b /\ tc_val' (tptr tschar) c /\ tc_val' (tptr tschar) d) as TC.
  { repeat (sep_apply mapsto_tc_val'); entailer!. }
  unfold data_at, field_at. rewrite prop_true_andp.
  2:{ exact FC. }
  simpl nested_field_type. rewrite data_at_rec_eq. simpl.
  unfold at_offset, array_pred, aggregate_pred.array_pred, aggregate_pred.rangespec, unfold_reptype. simpl.
  all: rewrite !by_value_data_at_rec_nonvolatile by reflexivity.
  all: rewrite !(isptr_offset_val_zero p) by (apply headptr_isptr; auto).
  all: unfold Znth; simpl; entailer!.
Qed.


Lemma str_cstring {cs : compspecs} sh n (L : list int) (s : list byte) p :
  map (Vint oo cast_int_int I8 Signed) L = map Vbyte (s ++ [Byte.zero]) ->
  n = Zlength s + 1 ->
  forallb (fun b => negb (Byte.eq b Byte.zero)) s = true ->
  data_at sh (tarray tschar n) (map (Vint oo cast_int_int I8 Signed) L) p |-- cstring sh s p.
Proof.
  intros E -> Hz. unfold cstring. rewrite E.
  apply andp_right; [apply prop_right | apply derives_refl].
  intro Hin. rewrite forallb_forall in Hz. specialize (Hz _ Hin).
  rewrite Byte.eq_true in Hz. discriminate.
Qed.

Lemma data_at_val_eq {cs : compspecs} sh t (v v' : reptype t) p :
  v = v' -> data_at sh t v p |-- data_at sh t v' p.
Proof. intros ->; auto. Qed.


Ltac to_cstr m p :=
  match goal with |- context [data_at ?sh (tarray tschar ?n) (map _ ?L) p] =>
    sep_apply (str_cstring sh n L m p ltac:(vm_compute; reflexivity) ltac:(reflexivity) ltac:(vm_compute; reflexivity))
  end.

(** Equal lists of [Vint]s whose proofs of range differ. *)
Ltac vint_list_eq :=
  vm_compute; repeat match goal with
  | |- cons _ _ = cons _ _ => f_equal
  | |- Vint _ = Vint _ => f_equal; apply Int.mkint_eq; reflexivity
  | |- nil = nil => reflexivity end.

(** Turn the initial values of [vars] into [data_at]s (VST's [process_globals]). *)
Ltac start_glob_wit :=
  simpl globvars2pred;
  match goal with |- semax ?D _ _ _ => pose (Delta := @abbreviate tycontext D); change D with Delta end;
  simple eapply semax_process_globvars;
  [process_globals
  | tryif (simple apply finish_process_globvars) then idtac else fail "not all globals processed" ];
  rewrite ?offset_val_unsigned_repr; simpl readonly2share;
  forward; rewrite sepcon_emp; go_lower.
