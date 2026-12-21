(** * SAT03–SAT06: the precondition of [ngx_http_parse_request_line] is satisfiable

    The precondition of the verified contract
    ([Verif_request_line_defs.ngx_http_parse_request_line_spec]), read off
    the funspec ([rl_Pre], [rl_Pre_is]: it is the [Pre] that
    [NDmk_funspec] carries, not a restatement), holds in a real memory for
    every byte string [s] with [|s| + 1 < Ptrofs.modulus] ([rl_pre_sat],
    SAT-B).  The instance is the one the end-to-end theorem's call uses
    ([Link.rl_call]): [pos = 0], the fresh request state, [cap = |s| + 1];
    the shares are [Ews] (the share VST gives a static variable; the
    contract asks only for writable / readable shares).

    The memory is the initial memory of a witness Clight program
    ([sat_prog s]) with the unit's types and four static variables: the
    request object [sat_req] (zero but [method = NGX_HTTP_UNKNOWN]), the
    buffer descriptor [sat_b] ([pos], [last] pointing into [sat_buf]),
    the bytes [sat_buf] (= [s] and one spare byte) and nginx's own
    [usual] table (the unit's [v_usual]).
    - SAT03 [sat_init_mem], [sat_world]: the program has an initial
      memory ([Genv.init_mem_exists]) and VST's [global_initializers]
      gives a resource map of every level holding [globvars2pred];
    - SAT04 [req_wit], [b_wit], [buf_wit], [usual_wit]: each variable's
      initial data is the contract's [req_at], [field_at]s, [data_at]
      plus [memory_block], [data_at] of [usual_vals];
    - SAT05 [rl_entails]: together, with the arguments [(sat_req, sat_b)]
      and the program's globals, they give the whole precondition (PROP,
      PARAMS, GLOBALS, SEP);
    - SAT06 [rl_pre_sat]: [SatPre (rl_Pre (sat_x s))]. *)

Require Import VST.floyd.proofauto.
Require VST.msl.ageable VST.veric.compcert_rmaps.
Require VST.veric.initialize VST.veric.Clight_initial_world VST.veric.juicy_mem VST.veric.initial_world.
From NginxFV Require Import ngx_http_parse_request_line Verif_request_line_defs SatPre SatMem.
Require Import compcert.export.Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Definition _sat_req : ident := $"sat_req".
Definition _sat_b : ident := $"sat_b".
Definition _sat_buf : ident := $"sat_buf".

Definition ofs_method : Z := nested_field_offset treq (DOT _method).

Definition req_gv : globvar type :=
  {| gvar_info := treq;
     gvar_init := [Init_space ofs_method; Init_int64 (Int64.repr 1);
                   Init_space (sizeof treq - ofs_method - 8)];
     gvar_readonly := false; gvar_volatile := false |}.

Definition b_gv (n : Z) : globvar type :=
  {| gvar_info := tbuf;
     gvar_init := [Init_addrof _sat_buf Ptrofs.zero; Init_addrof _sat_buf (Ptrofs.repr n);
                   Init_space (sizeof tbuf - 16)];
     gvar_readonly := false; gvar_volatile := false |}.

Definition buf_gv (s : list byte) : globvar type :=
  {| gvar_info := tarray tuchar (Zlength s + 1);
     gvar_init := map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) s ++ [Init_space 1];
     gvar_readonly := false; gvar_volatile := false |}.

Definition sat_defs (s : list byte) : list (ident * globdef (Ctypes.fundef function) type) :=
  [(_usual, Gvar v_usual); (_sat_req, Gvar req_gv); (_sat_b, Gvar (b_gv (Zlength s)));
   (_sat_buf, Gvar (buf_gv s))].

Definition sat_prog (s : list byte) : Clight.program :=
  {| prog_defs := sat_defs s; prog_public := []; prog_main := _main;
     prog_types := prog_types prog; prog_comp_env := prog_comp_env prog;
     prog_comp_env_eq := prog_comp_env_eq prog |}.

Lemma sat_names s : list_norepet (prog_defs_names (sat_prog s)).
Proof. unfold prog_defs_names; cbn [prog_defs sat_prog sat_defs map fst]. repeat constructor; simpl; intuition discriminate. Qed.

Lemma aligned_int8 (s : list byte) k :
  Genv.init_data_list_aligned k (map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) s ++ [Init_space 1]).
Proof.
  revert k; induction s; intros k; simpl.
  - split; [apply Z.divide_1_l | exact I].
  - split; [apply Z.divide_1_l | apply IHs].
Qed.

Ltac aligned_tac :=
  simpl; repeat split; try exact I;
  first [apply Z.divide_1_l | apply Zmod_divide; [vm_compute; discriminate | vm_compute; reflexivity]].

Lemma sat_init_mem s : exists m, Genv.init_mem (sat_prog s) = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  cbn [prog_defs sat_prog sat_defs In] in Hin.
  repeat (destruct Hin as [Hin|Hin]; [inversion Hin; subst; clear Hin|]); try contradiction.
  - split; [aligned_tac | intros i o Hi; simpl in Hi; repeat (destruct Hi as [Hi|Hi]; [discriminate|]); contradiction].
  - split; [aligned_tac | intros i o Hi; simpl in Hi; repeat (destruct Hi as [Hi|Hi]; [discriminate|]); contradiction].
  - split; [aligned_tac |].
    intros i o Hi. simpl in Hi.
    assert (i = _sat_buf) by (repeat (destruct Hi as [Hi|Hi]; [inversion Hi; reflexivity|]); contradiction). subst i.
    apply Genv.find_symbol_exists with (g := Gvar (buf_gv s)). cbn [prog_defs sat_prog sat_defs In]. right; right; right; left; reflexivity.
  - split; [apply aligned_int8 |].
    intros i o Hi. apply in_app_or in Hi as [Hi|Hi].
    + apply in_map_iff in Hi as (? & Hi & _). discriminate.
    + simpl in Hi. destruct Hi as [Hi|[]]. discriminate.
Qed.

Lemma int8_aligned (s : list byte) k :
  initialize.initializers_aligned k (map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) s ++ [Init_space 1]) = true.
Proof. revert k; induction s; intros k; simpl; auto. Qed.

Lemma int8_size (s : list byte) :
  init_data_list_size (map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) s ++ [Init_space 1]) = Zlength s + 1.
Proof.
  induction s; simpl; [reflexivity|]. rewrite IHs, Zlength_cons. lia.
Qed.

Lemma sat_aligned s : Zlength s + 1 < Ptrofs.modulus ->
  initialize.all_initializers_aligned (sat_prog s).
Proof.
  intros Hs. unfold initialize.all_initializers_aligned.
  cbn [initial_world.prog_vars initial_world.prog_vars' prog_defs sat_prog sat_defs forallb snd].
  rewrite !andb_true_iff. repeat split; try reflexivity.
  - apply int8_aligned.
  - cbn [buf_gv gvar_init]. rewrite int8_size. apply Z.ltb_lt. exact Hs.
Qed.

Lemma sat_world s n : Zlength s + 1 < Ptrofs.modulus ->
  exists phi : compcert_rmaps.RML.R.rmap, ageable.level phi = n /\
    predicates_hered.app_pred (initialize.globvars2pred (initialize.genviron2globals (filter_genv (globalenv (sat_prog s))))
                (initial_world.prog_vars (sat_prog s))) phi.
Proof.
  intros Hs. destruct (sat_init_mem s) as [m Hm].
  exists (juicy_mem.inflate_initial_mem m (initial_world.initial_core (Genv.globalenv (sat_prog s)) nil n)).
  split.
  - rewrite juicy_mem.inflate_initial_mem_level. apply initial_world.level_initial_core.
  - apply initialize.global_initializers; auto.
    + apply sat_names.
    + apply sat_aligned; auto.
    + constructor.
Qed.

(** ** The request object *)
Local Open Scope logic.

Definition fx0 : fixed := Fx (vl 0) (vl 0) nullval (vs 0) (vs 0) (vs 0) (vs 0)
  nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval.

Lemma req_fc b gfs : legal_nested_field treq gfs -> field_compatible treq gfs (Vptr b Ptrofs.zero).
Proof.
  intros L. apply headptr_field_compatible; auto.
  all: first [ exists b; reflexivity | apply la_env_cs_sound; reflexivity | reflexivity | vm_compute; reflexivity ].
Qed.

Lemma zfield sh b gfs o k (v : reptype (nested_field_type treq gfs)) :
  readable_share sh -> legal_nested_field treq gfs ->
  nested_field_offset treq gfs = o -> sizeof (nested_field_type treq gfs) = k ->
  fully_nonvolatile (rank_type cenv_cs (nested_field_type treq gfs)) (nested_field_type treq gfs) = true ->
  zero_val (nested_field_type treq gfs) = v ->
  mapsto_zeros k sh (Vptr b (Ptrofs.repr o)) |-- field_at sh treq gfs v (Vptr b Ptrofs.zero).
Proof.
  intros Hsh L <- <- NV <-. apply zeros_field; auto. apply req_fc; auto.
Qed.

Ltac zv :=
  match goal with |- zero_val (nested_field_type ?t ?gfs) = _ =>
    let ty := eval vm_compute in (nested_field_type t gfs) in
    change (nested_field_type t gfs) with ty;
    rewrite ?zero_val_Tint, ?zero_val_Tlong, ?zero_val_Tpointer; reflexivity end.

Ltac lnf := repeat split; vm_compute; repeat (first [exact I | left; reflexivity | right]).

Lemma method_fa b :
  mapsto Ews (Tlong Unsigned noattr) (Vptr b (Ptrofs.repr 440)) (Vlong (Int64.repr 1))
  |-- field_at Ews treq (DOT _method) (vl 1) (Vptr b Ptrofs.zero).
Proof.
  erewrite <- (mapsto_field_at Ews treq (DOT _method) (Vlong (Int64.repr 1)));
    [ | reflexivity | reflexivity | apply req_fc; lnf | apply JMeq_refl].
  unfold field_address. rewrite if_true by (apply req_fc; lnf).
  simpl. apply derives_refl.
Qed.

Definition req_mid b : mpred :=
  (TT * (field_at Ews treq (DOT _method) (vl 1) (Vptr b Ptrofs.zero) *
        mapsto_zeros 312 Ews (Vptr b (Ptrofs.repr 448))))%logic.

Lemma req_head b :
  mapsto_zeros 440 Ews (Vptr b Ptrofs.zero) *
  (mapsto Ews (Tlong Unsigned noattr) (Vptr b (Ptrofs.repr 440)) (Vlong (Int64.repr 1)) *
   (mapsto_zeros 312 Ews (Vptr b (Ptrofs.add (Ptrofs.repr 440) (Ptrofs.repr 8))) * emp))%logic
  |-- req_mid b.
Proof.
  unfold req_mid. apply sepcon_derives; [apply TT_right|]. apply sepcon_derives; [apply method_fa|].
  rewrite sepcon_emp, ptrofs_add_repr. apply derives_refl.
Qed.

Lemma zeros_take' sh b a n o k r m :
  0 <= a <= o -> 0 <= k -> r = o + k -> m = a + n - r -> 0 <= m -> a + n < Ptrofs.modulus ->
  mapsto_zeros n sh (Vptr b (Ptrofs.repr a)) |--
  mapsto_zeros k sh (Vptr b (Ptrofs.repr o)) * mapsto_zeros m sh (Vptr b (Ptrofs.repr r)) * TT.
Proof. intros; subst. apply zeros_take; lia. Qed.

Ltac zf b gfs a o k v :=
  let n := eval vm_compute in (760 - a) in
  let r := eval vm_compute in (o + k) in
  let m := eval vm_compute in (760 - (o + k)) in
  sep_apply (zeros_take' Ews b a n o k r m ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(rep_lia));
  sep_apply (zfield Ews b gfs o k v ltac:(auto) ltac:(lnf) ltac:(reflexivity) ltac:(reflexivity)
               ltac:(reflexivity) ltac:(zv)).

Lemma proto_split r :
  field_at Ews treq (DOT _http_protocol) (vl 0, nullval) r =
  (field_at Ews treq (DOT _http_protocol DOT _len) (vl 0) r *
   field_at Ews treq (DOT _http_protocol DOT _data) nullval r)%logic.
Proof. unfold_field_at 1%nat. reflexivity. Qed.

Lemma req_at_fresh r :
  fold_right_sepcon (req_at Ews fx0 nullval (vl (SpecRequestLine.sst_code (SpecRequestLine.s_q SpecRequestLine.fresh)))
                            (f_ver fx0) SpecRequestLine.fresh r) =
  fold_right_sepcon
    [field_at Ews treq (DOT _method) (vl 1) r; field_at Ews treq (DOT _http_version) (vl 0) r;
     field_at Ews treq (DOT _http_protocol) (vl 0, nullval) r;
     field_at Ews treq (DOT _complex_uri) (vs 0) r; field_at Ews treq (DOT _quoted_uri) (vs 0) r;
     field_at Ews treq (DOT _plus_in_uri) (vs 0) r; field_at Ews treq (DOT _empty_path_in_uri) (vs 0) r;
     field_at Ews treq (DOT _state) (vl 0) r;
     field_at Ews treq (DOT _uri_start) nullval r; field_at Ews treq (DOT _uri_end) nullval r;
     field_at Ews treq (DOT _uri_ext) nullval r; field_at Ews treq (DOT _args_start) nullval r;
     field_at Ews treq (DOT _request_start) nullval r; field_at Ews treq (DOT _request_end) nullval r;
     field_at Ews treq (DOT _method_end) nullval r; field_at Ews treq (DOT _schema_start) nullval r;
     field_at Ews treq (DOT _schema_end) nullval r; field_at Ews treq (DOT _host_start) nullval r;
     field_at Ews treq (DOT _host_end) nullval r;
     field_at Ews treq (DOT _http_minor) (vs 0) r; field_at Ews treq (DOT _http_major) (vs 0) r].
Proof. reflexivity. Qed.

Lemma req_wit (gv : globals) b :
  init_data_list2pred gv (gvar_init req_gv) Ews (Vptr b Ptrofs.zero)
  |-- fold_right_sepcon (req_at Ews fx0 nullval (vl (SpecRequestLine.sst_code (SpecRequestLine.s_q SpecRequestLine.fresh)))
                                (f_ver fx0) SpecRequestLine.fresh (Vptr b Ptrofs.zero)) * TT.
Proof.
  unfold req_gv, gvar_init, init_data_list2pred, init_data2pred.
  change (init_data_size (Init_space ofs_method)) with 440.
  change (init_data_size (Init_int64 (Int64.repr 1))) with 8.
  change (sizeof treq - ofs_method - 8) with 312. change ofs_method with 440.
  simpl offset_val. rewrite !Ptrofs.add_zero_l.
  (* the method *)
  eapply derives_trans; [apply req_head|]. unfold req_mid.
  (* the zero region after it *)
  zf b [StructField _http_version] 448 448 8 (vl 0). zf b [StructField _len; StructField _http_protocol] 456 488 8 (vl 0). zf b [StructField _data; StructField _http_protocol] 496 496 8 nullval.
  zf b [StructField _complex_uri] 504 544 4 (vs 0). zf b [StructField _quoted_uri] 548 548 4 (vs 0).
  zf b [StructField _plus_in_uri] 552 552 4 (vs 0). zf b [StructField _empty_path_in_uri] 556 556 4 (vs 0).
  zf b [StructField _state] 560 576 8 (vl 0).
  zf b [StructField _uri_start] 584 664 8 nullval. zf b [StructField _uri_end] 672 672 8 nullval. zf b [StructField _uri_ext] 680 680 8 nullval.
  zf b [StructField _args_start] 688 688 8 nullval. zf b [StructField _request_start] 696 696 8 nullval.
  zf b [StructField _request_end] 704 704 8 nullval. zf b [StructField _method_end] 712 712 8 nullval.
  zf b [StructField _schema_start] 720 720 8 nullval. zf b [StructField _schema_end] 728 728 8 nullval.
  zf b [StructField _host_start] 736 736 8 nullval. zf b [StructField _host_end] 744 744 8 nullval.
  zf b [StructField _http_minor] 752 752 2 (vs 0). zf b [StructField _http_major] 754 754 2 (vs 0).
  rewrite req_at_fresh. simpl fold_right_sepcon. rewrite proto_split.
  cancel.
Qed.

(** ** The buffer descriptor *)
Lemma tbuf_fc b gfs : legal_nested_field tbuf gfs -> field_compatible tbuf gfs (Vptr b Ptrofs.zero).
Proof.
  intros L. apply headptr_field_compatible; auto.
  all: first [ exists b; reflexivity | apply la_env_cs_sound; reflexivity | reflexivity | vm_compute; reflexivity ].
Qed.

Lemma pos_fa b p :
  mapsto Ews (Tpointer Tvoid noattr) (Vptr b Ptrofs.zero) p
  |-- field_at Ews tbuf (DOT _pos) p (Vptr b Ptrofs.zero).
Proof.
  rewrite <- (mapsto_pointer_void Ews tuchar noattr) by reflexivity.
  erewrite <- (mapsto_field_at Ews tbuf (DOT _pos) p);
    [ | reflexivity | reflexivity | apply tbuf_fc; lnf | apply JMeq_refl].
  unfold field_address. rewrite if_true by (apply tbuf_fc; lnf).
  simpl. apply derives_refl.
Qed.

Lemma last_fa b p :
  mapsto Ews (Tpointer Tvoid noattr) (Vptr b (Ptrofs.repr 8)) p
  |-- field_at Ews tbuf (DOT _last) p (Vptr b Ptrofs.zero).
Proof.
  rewrite <- (mapsto_pointer_void Ews tuchar noattr) by reflexivity.
  erewrite <- (mapsto_field_at Ews tbuf (DOT _last) p);
    [ | reflexivity | reflexivity | apply tbuf_fc; lnf | apply JMeq_refl].
  unfold field_address. rewrite if_true by (apply tbuf_fc; lnf).
  simpl. apply derives_refl.
Qed.

Lemma b_wit (gv : globals) bb bbuf n :
  gv _sat_buf = Vptr bbuf Ptrofs.zero ->
  init_data_list2pred gv (gvar_init (b_gv n)) Ews (Vptr bb Ptrofs.zero)
  |-- field_at Ews tbuf (DOT _pos) (offset_val 0 (Vptr bbuf Ptrofs.zero)) (Vptr bb Ptrofs.zero) *
      field_at Ews tbuf (DOT _last) (offset_val n (Vptr bbuf Ptrofs.zero)) (Vptr bb Ptrofs.zero) * TT.
Proof.
  intros Hg. unfold b_gv, gvar_init, init_data_list2pred, init_data2pred. rewrite !Hg.
  simpl offset_val. rewrite !Ptrofs.add_zero_l.
  change (init_data_size (Init_addrof _sat_buf Ptrofs.zero)) with 8.
  sep_apply (pos_fa bb (Vptr bbuf Ptrofs.zero)).
  sep_apply (last_fa bb (Vptr bbuf (Ptrofs.repr n))).
  rewrite ?Ptrofs.add_zero. cancel.
Qed.

(** ** The byte array *)
Lemma bytes_init (s : list byte) :
  map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) s =
  map (inttype2init_data I8) (map (fun b => Int.repr (Byte.unsigned b)) s).
Proof. rewrite map_map. reflexivity. Qed.

Lemma bytes_vals (s : list byte) :
  map (Basics.compose Vint (Cop.cast_int_int I8 Unsigned)) (map (fun b => Int.repr (Byte.unsigned b)) s) =
  map Vubyte s.
Proof.
  rewrite map_map. apply map_ext. intros c. unfold Basics.compose, Vubyte. simpl. f_equal.
  apply zero_ext_inrange. rewrite Int.unsigned_repr by (pose proof (Byte.unsigned_range_2 c); rep_lia).
  pose proof (Byte.unsigned_range_2 c). simpl. rep_lia.
Qed.

Lemma bytes_size (s : list byte) k :
  init_data_list_size (map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) s) = k -> k = Zlength s.
Proof.
  intros <-. induction s; simpl; auto. rewrite Zlength_cons, IHs. lia.
Qed.

Lemma buf_wit (gv : globals) bbuf (s : list byte) :
  Zlength s + 1 < Ptrofs.modulus ->
  init_data_list2pred gv (gvar_init (buf_gv s)) Ews (Vptr bbuf Ptrofs.zero)
  |-- data_at Ews (tarray tuchar (Zlength s)) (map Vubyte s) (Vptr bbuf Ptrofs.zero) *
      memory_block Ews (Zlength s + 1 - Zlength s) (offset_val (Zlength s) (Vptr bbuf Ptrofs.zero)).
Proof.
  intros Hm. unfold buf_gv, gvar_init.
  rewrite init_list_app by exact I.
  rewrite (bytes_size s _ eq_refl).
  rewrite bytes_init.
  replace (Zlength s) with (Zlength (map (fun b => Int.repr (Byte.unsigned b)) s)) at 1 by (rewrite Zlength_map; auto).
  sep_apply (init_array_data_at gv I8 Unsigned (map (fun b => Int.repr (Byte.unsigned b)) s) Ews bbuf
               ltac:(auto) ltac:(rewrite Zlength_map; simpl; lia)).
  rewrite bytes_vals, Zlength_map.
  apply sepcon_derives; [apply derives_refl|].
  replace (Zlength s + 1 - Zlength s) with 1 by lia.
  unfold init_data_list2pred, init_data2pred. rewrite sepcon_emp.
  apply mapsto_zeros_memory_block. auto.
Qed.

(** ** The [usual] table *)
Definition usual_ints : list int :=
  map (fun i => match i with Init_int32 x => x | _ => Int.zero end) (gvar_init v_usual).

Lemma usual_init_eq : gvar_init v_usual = map (inttype2init_data I32) usual_ints.
Proof. reflexivity. Qed.

Lemma usual_vals_eq : map (Basics.compose Vint (Cop.cast_int_int I32 Unsigned)) usual_ints = usual_vals.
Proof.
  unfold usual_vals. rewrite <- usual_init. unfold usual_ints. rewrite !map_map.
  simpl gvar_init. cbn [map]. unfold Basics.compose. simpl Cop.cast_int_int.
  rewrite !Int.repr_unsigned. reflexivity.
Qed.

Lemma usual_wit (gv : globals) bu :
  init_data_list2pred gv (gvar_init v_usual) Ews (Vptr bu Ptrofs.zero)
  |-- data_at Ews (tarray tuint 8) usual_vals (Vptr bu Ptrofs.zero).
Proof.
  rewrite usual_init_eq, <- usual_vals_eq.
  change 8 with (Zlength usual_ints).
  apply (init_array_data_at gv I32 Unsigned usual_ints Ews bu); [auto | simpl; rep_lia].
Qed.

(** ** SAT05, SAT06: the whole precondition *)
(** The precondition of the verified contract, read off the funspec. *)
Definition rl_Pre := ltac:(
  let sp := eval hnf in ngx_http_parse_request_line_spec in
  lazymatch sp with (_, NDmk_funspec _ _ _ ?Pre _) => exact Pre end).

Lemma rl_Pre_is : exists t c Post,
  snd ngx_http_parse_request_line_spec = NDmk_funspec t c _ rl_Pre Post.
Proof. do 3 eexists. reflexivity. Qed.


(** The witness program's global environment. *)
Definition sat_gv (s : list byte) : globals :=
  initialize.genviron2globals (filter_genv (globalenv (sat_prog s))).

Lemma sat_gv_ptr s id g :
  In (id, g) (prog_defs (sat_prog s)) -> exists b, sat_gv s id = Vptr b Ptrofs.zero.
Proof.
  intros H. destruct (Genv.find_symbol_exists (sat_prog s) id g H) as [b Hb].
  exists b. unfold sat_gv, initialize.genviron2globals, filter_genv. simpl. 
  change (Map.get (Genv.find_symbol (Genv.globalenv (sat_prog s))) id) with (Genv.find_symbol (Genv.globalenv (sat_prog s)) id).
  rewrite Hb. reflexivity.
Qed.








Lemma req_at_buf p q r :
  fold_right_sepcon (req_at Ews fx0 p (vl (SpecRequestLine.sst_code (SpecRequestLine.s_q SpecRequestLine.fresh)))
                            (f_ver fx0) SpecRequestLine.fresh r) =
  fold_right_sepcon (req_at Ews fx0 q (vl (SpecRequestLine.sst_code (SpecRequestLine.s_q SpecRequestLine.fresh)))
                            (f_ver fx0) SpecRequestLine.fresh r).
Proof. reflexivity. Qed.

Definition sat_ae (s : list byte) : argsEnviron :=
  (filter_genv (globalenv (sat_prog s)), [sat_gv s _sat_req; sat_gv s _sat_b]).

Definition sat_x (s : list byte) :=
  (Ews, Ews, Ews, Ews, sat_gv s _sat_req, sat_gv s _sat_b, sat_gv s _sat_buf, s,
   Zlength s + 1, 0, SpecRequestLine.fresh, fx0, sat_gv s).

Lemma rl_entails s : Zlength s + 1 < Ptrofs.modulus ->
  initialize.globvars2pred (sat_gv s) (initial_world.prog_vars (sat_prog s))
  |-- rl_Pre (sat_x s) (sat_ae s) * TT.
Proof.
  intros Hs. pose proof (Zlength_nonneg s).
  destruct (sat_gv_ptr s _usual (Gvar v_usual) ltac:(simpl; auto)) as [bu Hu].
  destruct (sat_gv_ptr s _sat_req (Gvar req_gv) ltac:(simpl; auto)) as [br Hr].
  destruct (sat_gv_ptr s _sat_b (Gvar (b_gv (Zlength s))) ltac:(simpl; auto)) as [bb Hb].
  destruct (sat_gv_ptr s _sat_buf (Gvar (buf_gv s)) ltac:(simpl; auto)) as [bf Hf].
  unfold initialize.globvars2pred.
  cbn [initial_world.prog_vars initial_world.prog_vars' prog_defs sat_prog sat_defs map fold_right].
  unfold initialize.globvar2pred. cbn [fst snd gvar_volatile gvar_readonly v_usual req_gv b_gv buf_gv initialize.readonly2share].
  rewrite Hu, Hr, Hb, Hf. rewrite ?sl_sepcon, sl_emp.
  eapply derives_trans.
  { apply sepcon_derives; [apply usual_wit|].
    apply sepcon_derives; [apply req_wit|].
    apply sepcon_derives; [apply (b_wit (sat_gv s) bb bf (Zlength s) Hf)|].
    apply sepcon_derives; [apply (buf_wit (sat_gv s) bf s Hs)|].
    apply derives_refl. }
  unfold rl_Pre, sat_x, sat_ae. cbv beta iota zeta.
  eapply derives_trans; [|apply pre_intro;
    [ simpl; repeat match goal with |- _ /\ _ => split end;
      first [ apply writable_Ews | apply writable_readable_share, writable_Ews | apply SpecRequestLine.safe_fresh | exact I | lia ]
    | reflexivity | reflexivity ]].
  rewrite (req_at_buf nullval (Vptr bf Ptrofs.zero)).
  rewrite Hu, Hr, Hb, Hf.
  unfold fold_right_sepcon at 2. cancel.
  Unshelve. all: exact 0.
Qed.

(** SAT06 (SAT-B): for every byte string that fits in memory, the full
    precondition of [ngx_http_parse_request_line_spec] is satisfiable at
    every step index, with [pos = 0], the fresh request state and all
    shares [Ews]. *)
Theorem rl_pre_sat (s : list byte) :
  Zlength s + 1 < Ptrofs.modulus -> SatPre (rl_Pre (sat_x s)).
Proof.
  intros Hs n. destruct (sat_world s n Hs) as (phi & Hl & Hw).
  exists (sat_ae s), phi. split; [exact Hl|].
  eapply app_pred_derives; [apply rl_entails; exact Hs | exact Hw].
Qed.

