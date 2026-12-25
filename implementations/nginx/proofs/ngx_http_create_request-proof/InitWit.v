(** * IV224, IV225: the premises can be met, and a run returns a request

    [wprog]: the unit's program with a small allocator in place of the three
    allocation functions, and global variables for the connection, its log,
    the log's context and the configuration.  [ngx_pcalloc] hands out the
    eight 4096-byte slots of a zeroed static array, one per call, and then
    NULL.

    - [slot_alloc]: this allocator meets the contract [ReqMem.Alloc];
    - [wit_entry]: the program's initial memory meets [Entry];
    - [wit_run]: from it, [ngx_http_create_request] returns a request;
    - [init_run_exact]: so [InitRun] of this program is exactly
      [SpecRequestInit.new_request].

    This is a model of an allocator, not nginx's. *)

From Stdlib Require Import String List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem ClightExec InitRun CreateRun.
From NginxFV Require SpecJoinWit.
Import ListNotations.
Local Open Scope Z_scope.


Definition _w_used : ident := ident_of_string "w_used"%string.
Definition _w_n : ident := ident_of_string "w_n"%string.
Definition _w_slots : ident := ident_of_string "w_slots"%string.
Definition _w_conn : ident := ident_of_string "w_conn"%string.
Definition _w_log : ident := ident_of_string "w_log"%string.
Definition _w_lctx : ident := ident_of_string "w_lctx"%string.
Definition _w_hc : ident := ident_of_string "w_hc"%string.
Definition _w_ctx : ident := ident_of_string "w_ctx"%string.
Definition _w_confs : ident := ident_of_string "w_confs"%string.
Definition _w_conf : ident := ident_of_string "w_conf"%string.
Definition _w_time : ident := ident_of_string "w_time"%string.
(** For [HandWit]: *)
Definition _w_closed : ident := ident_of_string "w_closed"%string.
Definition _w_rev : ident := ident_of_string "w_rev"%string.
Definition _w_wev : ident := ident_of_string "w_wev"%string.
Definition _w_pool : ident := ident_of_string "w_pool"%string.
Definition _w_buf : ident := ident_of_string "w_buf"%string.
Definition _w_bytes : ident := ident_of_string "w_bytes"%string.
Definition _w_req : ident := ident_of_string "w_req"%string.
Definition _w_req2 : ident := ident_of_string "w_req2"%string.
Definition _w_hc2 : ident := ident_of_string "w_hc2"%string.
Definition _w_link1 : ident := ident_of_string "w_link1"%string.
Definition _w_link2 : ident := ident_of_string "w_link2"%string.
Definition _w_buf1 : ident := ident_of_string "w_buf1"%string.
Definition _w_lbuf : ident := ident_of_string "w_lbuf"%string.
Definition _w_lbytes : ident := ident_of_string "w_lbytes"%string.

Notation tpool := (Tstruct _ngx_pool_s noattr).
Notation tslots := (tarray tuchar 32768).

(** [return (ngx_pool_t * ) &w_used;] *)
Definition f_create : function := {|
  fn_return := tptr tpool; fn_callconv := cc_default; fn_params := (_size, tulong) :: (_log, tptr tlog) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := Sreturn (Some (Ecast (Eaddrof (Evar _w_used tulong) (tptr tulong)) (tptr tpool))) |}.
(** [n = w_used; if (n >= 8 || size > 4096) return NULL; w_used = n + 1; return w_slots + n * 4096;] *)
Definition f_pcalloc : function := {|
  fn_return := tptr tvoid; fn_callconv := cc_default; fn_params := (_pool, tptr tpool) :: (_size, tulong) :: nil; fn_vars := nil; fn_temps := (_w_n, tulong) :: nil;
  fn_body :=
    Ssequence (Sset _w_n (Evar _w_used tulong))
    (Ssequence (Sifthenelse (Ebinop Oge (Etempvar _w_n tulong) (Econst_long (Int64.repr 8) tulong) tint) (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))) Sskip)
    (Ssequence (Sifthenelse (Ebinop Ogt (Etempvar _size tulong) (Econst_long (Int64.repr 4096) tulong) tint) (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))) Sskip)
    (Ssequence (Sassign (Evar _w_used tulong) (Ebinop Oadd (Etempvar _w_n tulong) (Econst_long (Int64.repr 1) tulong) tulong))
      (Sreturn (Some (Ebinop Oadd (Evar _w_slots tslots) (Ebinop Omul (Etempvar _w_n tulong) (Econst_long (Int64.repr 4096) tulong) tulong) (tptr tuchar))))))) |}.

(** For [BodyWit]: *)
Definition _w_d : ident := ident_of_string "w_d"%string.
Definition _w_s : ident := ident_of_string "w_s"%string.
Definition _w_len : ident := ident_of_string "w_len"%string.
Definition _w_x : ident := ident_of_string "w_x"%string.
Definition _w_req3 : ident := ident_of_string "w_req3"%string.
Definition _w_req4 : ident := ident_of_string "w_req4"%string.
Definition _w_req5 : ident := ident_of_string "w_req5"%string.
Definition _w_req6 : ident := ident_of_string "w_req6"%string.
Definition _w_conn2 : ident := ident_of_string "w_conn2"%string.
Definition _w_conn3 : ident := ident_of_string "w_conn3"%string.
Definition _w_rev2 : ident := ident_of_string "w_rev2"%string.
Definition _w_rev3 : ident := ident_of_string "w_rev3"%string.
Definition _w_buf2 : ident := ident_of_string "w_buf2"%string.
Definition _w_buf3 : ident := ident_of_string "w_buf3"%string.
Definition _w_bytes2 : ident := ident_of_string "w_bytes2"%string.
Definition _w_bytes3 : ident := ident_of_string "w_bytes3"%string.
Definition _w_rb1 : ident := ident_of_string "w_rb1"%string.
Definition _w_rb2 : ident := ident_of_string "w_rb2"%string.
Definition _w_rbytes1 : ident := ident_of_string "w_rbytes1"%string.
Definition _w_rbytes2 : ident := ident_of_string "w_rbytes2"%string.
Definition _w_hc3 : ident := ident_of_string "w_hc3"%string.
Definition _w_flink : ident := ident_of_string "w_flink"%string.
Definition _w_fbuf : ident := ident_of_string "w_fbuf"%string.
Definition _w_fbytes : ident := ident_of_string "w_fbytes"%string.
Definition _w_confs2 : ident := ident_of_string "w_confs2"%string.
Definition _w_conf2 : ident := ident_of_string "w_conf2"%string.

(** For [HandWit]: the callees of [ngx_http_set_keepalive] outside the
    unit.  [ngx_http_close_connection] leaves a mark, the others return. *)
Definition f_free : function := {|
  fn_return := tvoid; fn_callconv := cc_default; fn_params := (_r, tptr treq) :: (_size, tlong) :: nil; fn_vars := nil; fn_temps := nil; fn_body := Sreturn None |}.
Definition f_rdev : function := {|
  fn_return := tlong; fn_callconv := cc_default; fn_params := (_rev, tptr (Tstruct _ngx_event_s noattr)) :: (_size, tulong) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := Sreturn (Some (Econst_long Int64.zero tlong)) |}.
Definition f_timer : function := {|
  fn_return := tvoid; fn_callconv := cc_default; fn_params := (_rev, tptr (Tstruct _ngx_event_s noattr)) :: nil; fn_vars := nil; fn_temps := nil; fn_body := Sreturn None |}.
Definition f_close : function := {|
  fn_return := tvoid; fn_callconv := cc_default; fn_params := (_c, tptr tconn) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := Ssequence (Sassign (Evar _w_closed tulong) (Econst_long Int64.one tulong)) (Sreturn None) |}.

(** For [BodyWit]: [memcpy], byte by byte. *)
Definition e_at (p : ident) : expr := Ederef (Ebinop Oadd (Ecast (Etempvar p (tptr tvoid)) (tptr tuchar)) (Etempvar _w_n tulong) (tptr tuchar)) tuchar.
Definition f_memcpy : function := {|
  fn_return := tptr tvoid; fn_callconv := cc_default; fn_params := (_w_d, tptr tvoid) :: (_w_s, tptr tvoid) :: (_w_len, tulong) :: nil; fn_vars := nil;
  fn_temps := (_w_n, tulong) :: (_w_x, tuchar) :: nil;
  fn_body :=
    Ssequence (Sset _w_n (Econst_long Int64.zero tulong))
    (Ssequence (Swhile (Ebinop Olt (Etempvar _w_n tulong) (Etempvar _w_len tulong) tint)
      (Ssequence (Sset _w_x (e_at _w_s))
      (Ssequence (Sassign (e_at _w_d) (Etempvar _w_x tuchar))
        (Sset _w_n (Ebinop Oadd (Etempvar _w_n tulong) (Econst_long Int64.one tulong) tulong)))))
      (Sreturn (Some (Etempvar _w_d (tptr tvoid))))) |}.

Definition gv (t : type) (l : list init_data) : globdef fundef type := Gvar {| gvar_info := t; gvar_init := l; gvar_readonly := false; gvar_volatile := false |}.
Definition at0 (i : ident) : init_data := Init_addrof i Ptrofs.zero.
Definition swap (d : ident * globdef fundef type) : ident * globdef fundef type :=
  let '(i, g) := d in
  (i, if ident_eq i _ngx_create_pool then Gfun (Internal f_create)
      else if ident_eq i _ngx_palloc then Gfun (Internal f_pcalloc)
      else if ident_eq i _ngx_pcalloc then Gfun (Internal f_pcalloc)
      else if ident_eq i _ngx_http_free_request then Gfun (Internal f_free)
      else if ident_eq i _ngx_handle_read_event then Gfun (Internal f_rdev)
      else if ident_eq i _ngx_event_del_timer then Gfun (Internal f_timer)
      else if ident_eq i _ngx_http_close_connection then Gfun (Internal f_close)
      else if ident_eq i _memcpy then Gfun (Internal f_memcpy)
      else if ident_eq i _ngx_posted_events then gv (Tstruct _ngx_queue_s noattr) [at0 _ngx_posted_events; at0 _ngx_posted_events]
      else if ident_eq i _ngx_http_core_module then gv (Tstruct _ngx_module_s noattr) [Init_int64 Int64.zero; Init_space 192]
      else if ident_eq i _ngx_http_max_module then gv tulong [Init_int64 Int64.one]
      else if ident_eq i _ngx_cached_time then gv (tptr (Tstruct _ngx_time_t_s noattr)) [at0 _w_time]
      else g).
(** The bytes in the buffer of the request that ends: CR LF, consumed, and
    [GET /]. *)
Definition in_w : list Z := [13; 10; 71; 69; 84; 32; 47].
Definition in_bytes : list init_data := map (fun z => Init_int8 (Int.repr z)) (in_w ++ [0]).
(** A request with [connection], [loc_conf], [header_in] and
    [http_connection]. *)
Definition old_req (b hc : ident) : list init_data :=
  [Init_space 8; at0 _w_conn; Init_space 24; at0 _w_confs; Init_space 48; at0 b; Init_space 992; at0 hc; Init_space 240].
(** For [BodyWit].  A request with [Content-Length: 3] whose head begins
    behind the request before it: the bytes of [SpecJoinWit]. *)
Definition body_w : list Z := Eval cbv in SpecJoinWit.w_mem.
Definition body_req : list init_data :=
  [Init_space 8; at0 _w_conn2; Init_space 24; at0 _w_confs; Init_space 48; at0 _w_buf2; Init_space 320; Init_int64 (Int64.repr 3); Init_space 552; at0 _w_req3; Init_space 104; at0 _w_hc; Init_space 240].
(** Requests whose body went into a buffer of its own; [w_rb1] and [w_rb2]
    hold the bytes behind it, [GET /] and [GET /abc]. *)
Definition read_req (hc : ident) : list init_data :=
  [Init_space 8; at0 _w_conn3; Init_space 16; at0 _w_confs2; at0 _w_confs; Init_space 48; at0 _w_buf3; Init_space 992; at0 hc; Init_space 240].
Definition rest1 : list Z := [71; 69; 84; 32; 47].
Definition rest2 : list Z := [71; 69; 84; 32; 47; 97; 98; 99].
Definition chars (w : list Z) : list init_data := map (fun z => Init_int8 (Int.repr z)) w.
Definition conn_of (hc rev buf : ident) : list init_data :=
  [at0 hc; at0 rev; at0 _w_wev; Init_space 56; at0 _w_log; at0 _w_pool; Init_space 72; at0 buf; Init_space 48].
(** One structure stands for the three configurations of the core module:
    the fields read are [error_log] and zeros. *)
Definition wdefs : list (ident * globdef fundef type) := map swap global_definitions ++
  [(_w_used, gv tulong [Init_int64 Int64.zero]); (_w_slots, gv tslots [Init_space 32768]);
   (_w_conn, gv tconn [at0 _w_hc; at0 _w_rev; at0 _w_wev; Init_space 56; at0 _w_log; at0 _w_pool; Init_space 72; at0 _w_buf; Init_space 48]);
   (_w_log, gv tlog [Init_space 40; at0 _w_lctx; Init_space 32]);
   (_w_lctx, gv (Tstruct _ngx_http_log_ctx_s noattr) [Init_space 24]);
   (_w_hc, gv (Tstruct _ngx_http_connection_t_s noattr) [Init_space 8; at0 _w_ctx; Init_space 40]);
   (_w_ctx, gv (Tstruct _ngx_http_conf_ctx_t_s noattr) [at0 _w_confs; at0 _w_confs; at0 _w_confs]);
   (_w_confs, gv (tptr tvoid) [at0 _w_conf]);
   (_w_conf, gv (Tstruct _ngx_http_core_loc_conf_s noattr) [Init_space 664; at0 _w_log; Init_space 24]);
   (_w_time, gv (Tstruct _ngx_time_t_s noattr) [Init_space 24]);
   (_w_closed, gv tulong [Init_int64 Int64.zero]);
   (_w_rev, gv (Tstruct _ngx_event_s noattr) [at0 _w_conn; Init_space 96]);
   (_w_wev, gv (Tstruct _ngx_event_s noattr) [Init_space 104]);
   (_w_pool, gv tpool [Init_space 80]);
   (_w_buf, gv (Tstruct _ngx_buf_s noattr) [Init_addrof _w_bytes (Ptrofs.repr 2); Init_addrof _w_bytes (Ptrofs.repr 7); Init_space 64]);
   (_w_bytes, gv (tarray tuchar 8) in_bytes);
   (_w_req, gv treq (old_req _w_buf _w_hc));
   (_w_req2, gv treq (old_req _w_lbuf _w_hc2));
   (_w_hc2, gv (Tstruct _ngx_http_connection_t_s noattr) [Init_space 8; at0 _w_ctx; at0 _w_link1; Init_space 32]);
   (_w_link1, gv (Tstruct _ngx_chain_s noattr) [at0 _w_lbuf; at0 _w_link2]);
   (_w_link2, gv (Tstruct _ngx_chain_s noattr) [at0 _w_buf1; Init_int64 Int64.zero]);
   (_w_buf1, gv (Tstruct _ngx_buf_s noattr) [Init_space 32; at0 _w_bytes; Init_space 40]);
   (_w_lbuf, gv (Tstruct _ngx_buf_s noattr) [Init_addrof _w_lbytes (Ptrofs.repr 2); Init_addrof _w_lbytes (Ptrofs.repr 7); Init_space 64]);
   (_w_lbytes, gv (tarray tuchar 8) in_bytes);
   (_w_req3, gv treq body_req);
   (_w_conn2, gv tconn (conn_of _w_hc _w_rev2 _w_buf2));
   (_w_rev2, gv (Tstruct _ngx_event_s noattr) [at0 _w_conn2; Init_space 96]);
   (_w_buf2, gv (Tstruct _ngx_buf_s noattr) [Init_addrof _w_bytes2 (Ptrofs.repr 74); Init_addrof _w_bytes2 (Ptrofs.repr 82); Init_space 16; at0 _w_bytes2; Init_addrof _w_bytes2 (Ptrofs.repr 128); Init_space 32]);
   (_w_bytes2, gv (tarray tuchar 128) (chars body_w ++ [Init_space 46]));
   (_w_req4, gv treq (read_req _w_hc));
   (_w_req5, gv treq (read_req _w_hc3));
   (_w_req6, gv treq (read_req _w_hc));
   (_w_conn3, gv tconn (conn_of _w_hc _w_rev3 _w_buf3));
   (_w_rev3, gv (Tstruct _ngx_event_s noattr) [at0 _w_conn3; Init_space 96]);
   (_w_buf3, gv (Tstruct _ngx_buf_s noattr) [Init_addrof _w_bytes3 (Ptrofs.repr 2); Init_addrof _w_bytes3 (Ptrofs.repr 2); Init_space 16; at0 _w_bytes3; Init_addrof _w_bytes3 (Ptrofs.repr 8); Init_space 32]);
   (_w_bytes3, gv (tarray tuchar 8) (chars [13; 10] ++ [Init_space 6]));
   (_w_rb1, gv (Tstruct _ngx_buf_s noattr) [Init_addrof _w_rbytes1 (Ptrofs.repr 3); Init_addrof _w_rbytes1 (Ptrofs.repr 8); Init_space 64]);
   (_w_rbytes1, gv (tarray tuchar 9) (chars ([97; 98; 99] ++ rest1 ++ [0])));
   (_w_rb2, gv (Tstruct _ngx_buf_s noattr) [Init_addrof _w_rbytes2 (Ptrofs.repr 3); Init_addrof _w_rbytes2 (Ptrofs.repr 11); Init_space 64]);
   (_w_rbytes2, gv (tarray tuchar 12) (chars ([97; 98; 99] ++ rest2 ++ [0])));
   (_w_hc3, gv (Tstruct _ngx_http_connection_t_s noattr) [Init_space 8; at0 _w_ctx; Init_space 16; at0 _w_flink; Init_space 16]);
   (_w_flink, gv (Tstruct _ngx_chain_s noattr) [at0 _w_fbuf; Init_int64 Int64.zero]);
   (_w_fbuf, gv (Tstruct _ngx_buf_s noattr) [at0 _w_fbytes; at0 _w_fbytes; Init_space 16; at0 _w_fbytes; Init_addrof _w_fbytes (Ptrofs.repr 16); Init_space 32]);
   (_w_fbytes, gv (tarray tuchar 16) [Init_space 16]);
   (_w_confs2, gv (tptr tvoid) [at0 _w_conf2]);
   (_w_conf2, gv (Tstruct _ngx_http_core_srv_conf_t_s noattr) [Init_space 112; Init_int64 (Int64.repr 16); Init_space 64])].
Definition wprog : Clight.program := mkprogram composites wdefs public_idents _main Logic.I.
Definition wge : genv := globalenv wprog.

Definition fd_create := Internal f_create.
Definition fd_palloc := Internal f_pcalloc.
Definition fd_pcalloc := Internal f_pcalloc.
Definition fd_destroy : fundef :=
  External (EF_external "ngx_destroy_pool" (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default)) ((tptr tpool) :: nil) tvoid cc_default.

Definition blk (i : ident) : block := match Genv.find_symbol wge i with Some b => b | None => 1%positive end.
Definition bused := Eval vm_compute in blk _w_used.
Definition bslots := Eval vm_compute in blk _w_slots.

Lemma comp_env_defs c d1 d2 p i w : prog_comp_env (mkprogram c d1 p i w) = prog_comp_env (mkprogram c d2 p i w).
Proof. unfold mkprogram. destruct (build_composite_env' c w). reflexivity. Qed.

Lemma wit_unit : Unit wge fd_create fd_palloc fd_pcalloc fd_destroy.
Proof.
  split; [apply comp_env_defs|..].
  all: match goal with |- exists b, Genv.find_symbol _ ?i = _ /\ _ => exists (blk i) end; split; vm_compute; reflexivity.
Qed.

(** ** The allocator meets the contract *)

(** [n] slots are handed out, and the others are zero. *)
Definition Used (m : mem) (n : Z) : Prop :=
  0 <= n <= 8 /\ Mem.load Mint64 m bused 0 = Some (Vlong (Int64.repr n)) /\
  forall i, 4096 * n <= i < 32768 -> Mem.loadbytes m bslots i 1 = Some [Byte Byte.zero].
Definition w_ready (m : mem) : Prop := exists n, Used m n.
(** The callers have every block but the counter, and the slots handed out. *)
Definition w_own (m : mem) (x : region) : Prop :=
  let '(b, lo, len) := x in b <> bused /\ (b = bslots -> exists n, Used m n /\ lo + len <= 4096 * n).
(** One allocator serves every pool: which one is asked does not matter. *)
Definition w_pool (m : mem) (p : val) : Prop := w_ready m.

Lemma used_det m a b : Used m a -> Used m b -> a = b.
Proof.
  intros (Ra & La & _) (Rb & Lb & _). rewrite La in Lb. assert (E : Int64.unsigned (Int64.repr a) = Int64.unsigned (Int64.repr b)) by congruence. clear La Lb.
  rewrite !Int64.unsigned_repr in E by (change Int64.max_unsigned with 18446744073709551615; lia). exact E.
Qed.

Lemma slots_used : bslots <> bused.
Proof. discriminate. Qed.

Lemma used_store m y ch b z v m' n : w_own m y -> (forall i, z <= i < z + size_chunk ch -> inr y b i) ->
  Mem.store ch m b z v = Some m' -> Used m n -> Used m' n.
Proof.
  destruct y as [[b1 lo] len]. intros [N O] I S U. pose proof (size_chunk_pos ch) as Sz.
  assert (b1 = b) as -> by (destruct (I z ltac:(lia)); auto). destruct U as (Rn & Ld & Z0). split; [exact Rn|]. split.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by auto. exact Ld.
  - intros i Hi. rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ S); [exact (Z0 i Hi)|]. destruct (Pos.eq_dec bslots b) as [<-|D]; [|auto].
    right. right. destruct (O eq_refl) as (n' & U' & L). rewrite <- (used_det _ _ _ (conj Rn (conj Ld Z0)) U') in L.
    destruct (I (z + size_chunk ch - 1) ltac:(lia)). lia.
Qed.

Lemma own_store m x y ch b z v m' : w_own m x -> w_own m y -> (forall i, z <= i < z + size_chunk ch -> inr y b i) ->
  Mem.store ch m b z v = Some m' -> w_own m' x.
Proof.
  intros X Y I S. destruct x as [[b1 lo] len]. destruct X as [N O]. split; [exact N|]. intros E. destruct (O E) as (n & U & L).
  exists n. split; [exact (used_store _ _ _ _ _ _ _ _ Y I S U)|exact L].
Qed.

(** The value of an expression, by [ClightExec.ev]. *)
Definition known_mem (n : Z) : amem := mkA [(Mint64, bused, 0, Vlong (Int64.repr n))] [] [].
Lemma known_rep m n : Used m n -> Rep m (known_mem n).
Proof. intros (_ & L & _). split; repeat constructor. exact L. Qed.
Lemma value m n le x v w : Used m n -> eval_expr wge empty_env le m x v -> fst (ev wge (known_mem n) le x) = Some w -> v = w.
Proof. intros U Ev H. exact (expr_det _ _ _ _ _ _ _ Ev (proj1 (ev_sound _ _ _ le (known_rep _ _ U) x) _ H)). Qed.

Lemma create_ok args m v m' : w_ready m -> returns wge fd_create args m v m' -> keeps w_own m m' /\ (v = Vnullptr \/ w_pool m' v).
Proof.
  intros [n U] (K & CK & R). revert v m' R. apply (posted wge K (fun v m' => keeps w_own m m' /\ (v = Vnullptr \/ w_pool m' v)) (Callstate fd_create args K m)); intros TR.
  apply p_entry. intros e le m1 En. inv En. match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end.
  apply p_return. intros v2 v Ev C. eapply value with (w := Vptr bused Ptrofs.zero) in Ev; [|eassumption|vm_compute; reflexivity]. subst v2. vm_compute in C. injection C as <-.
  rewrite is_call_same by exact CK. apply p_ret. split; [intros x X; split; [exact X|apply Mem.unchanged_on_refl]|]. right. exists n. exact U.
Qed.

(** Case by case on the number of slots. *)
Ltac each H := repeat (destruct H as [H|H]); subst.

(** The code that hands out a slot. *)
Lemma slot_ptr n : 0 <= n < 8 -> exists o, fst (ev wge (known_mem n) (PTree.set _w_n (Vlong (Int64.repr n)) (PTree.empty _))
    (Ebinop Oadd (Evar _w_slots tslots) (Ebinop Omul (Etempvar _w_n tulong) (Econst_long (Int64.repr 4096) tulong) tulong) (tptr tuchar))) = Some (Vptr bslots o) /\
  Ptrofs.unsigned o = 4096 * n.
Proof.
  intros H. assert (C : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7) by lia. each C; eexists; (split; [vm_compute; reflexivity|]); vm_compute; reflexivity.
Qed.

Lemma read_used x le : fst (ev wge (mkA [(Mint64, bused, 0, x)] [] []) le (Evar _w_used tulong)) = Some x.
Proof. vm_compute. reflexivity. Qed.
Lemma loc_used a le : snd (ev wge a le (Evar _w_used tulong)) = Some (bused, Ptrofs.zero, Full).
Proof. vm_compute. reflexivity. Qed.

Lemma big a x y : abin wge a Ogt (Vlong x) tulong (Vlong y) tulong = Some (Val.of_bool (Int64.ltu y x)).
Proof.
  unfold abin. replace (sem_binary_operation wge Ogt (Vlong x) tulong (Vlong y) tulong Mem.empty) with (Some (Val.of_bool (Int64.ltu y x))) by reflexivity.
  destruct (Int64.ltu y x); reflexivity.
Qed.

Lemma pcalloc_ok p sz m v m' : w_pool m p -> returns wge fd_pcalloc [p; Vlong sz] m v m' ->
  keeps w_own m m' /\ w_pool m' p /\
  (v = Vnullptr \/ exists b o, v = Vptr b o /\ (8 | Ptrofs.unsigned o) /\ Ptrofs.unsigned o + Int64.unsigned sz <= Ptrofs.max_unsigned /\
     w_own m' (b, Ptrofs.unsigned o, Int64.unsigned sz) /\
     (forall x, w_own m x -> apart x (b, Ptrofs.unsigned o, Int64.unsigned sz)) /\
     (forall i, 0 <= i < Int64.unsigned sz -> Mem.loadbytes m' b (Ptrofs.unsigned o + i) 1 = Some [Byte Byte.zero])).
Proof.
  intros [n U] (K & CK & R). revert v m' R.
  match goal with |- forall v m', _ -> ?P => apply (posted wge K (fun v m' => P) (Callstate fd_pcalloc [p; Vlong sz] K m)); intros TR end.
  assert (Null : forall k le, call_cont k = K -> Post wge K (fun v m' => keeps w_own m m' /\ w_pool m' p /\
     (v = Vnullptr \/ exists b o, v = Vptr b o /\ (8 | Ptrofs.unsigned o) /\ Ptrofs.unsigned o + Int64.unsigned sz <= Ptrofs.max_unsigned /\
     w_own m' (b, Ptrofs.unsigned o, Int64.unsigned sz) /\
     (forall x, w_own m x -> apart x (b, Ptrofs.unsigned o, Int64.unsigned sz)) /\
     (forall i, 0 <= i < Int64.unsigned sz -> Mem.loadbytes m' b (Ptrofs.unsigned o + i) 1 = Some [Byte Byte.zero])))
     (State f_pcalloc (Sreturn (Some (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)))) k empty_env le m)).
  { intros k le Ck. apply p_return. intros v2 v Ev C. eapply value in Ev; [|exact U|vm_compute; reflexivity]. subst v2. vm_compute in C. injection C as <-.
    rewrite Ck. apply p_ret. split; [intros x X; split; [exact X|apply Mem.unchanged_on_refl]|]. split; [exists n; exact U|]. left. reflexivity. }
  apply p_entry. intros e le m1 En. inv En. match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end. rename m1 into m.
  match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => injection H as <- end. cbn [fn_body f_pcalloc].
  repeat match goal with H : list_norepet _ |- _ => clear H | H : list_disjoint _ _ |- _ => clear H end.
  apply p_seq, p_set. intros vn Ev. eapply value in Ev; [|exact U|apply read_used]. subst vn. apply p_skip.
  set (le := PTree.set _w_n (Vlong (Int64.repr n)) _).
  assert (Ln : le ! _w_n = Some (Vlong (Int64.repr n))) by apply PTree.gss.
  assert (Lz : le ! _size = Some (Vlong sz)) by reflexivity.
  assert (Rn := proj1 U).
  apply p_seq, p_if. intros v b Ev Bv. eapply value with (w := Val.of_bool (negb (Int64.ltu (Int64.repr n) (Int64.repr 8)))) in Ev;
    [|exact U|cbn [ev fst]; rewrite Ln; assert (C : (n = 0 \/ n = 1 \/ n = 2 \/ n = 3) \/ (n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8)) by lia; each C; vm_compute; reflexivity]. subst v.
  assert (Lt : b = false -> n < 8).
  { intros ->. assert (C : (n = 0 \/ n = 1 \/ n = 2 \/ n = 3) \/ (n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8)) by lia. each C; try lia. vm_compute in Bv. discriminate Bv. }
  destruct b; [apply Null; exact (is_call_same _ CK)|]. specialize (Lt eq_refl). clear Bv. apply p_skip.
  apply p_seq, p_if. intros v b Ev Bv.
  eapply value with (w := Val.of_bool (Int64.ltu (Int64.repr 4096) sz)) in Ev; [|exact U|cbn [ev fst]; rewrite Lz; apply big]. subst v.
  assert (Bz : b = Int64.ltu (Int64.repr 4096) sz) by (destruct (Int64.ltu (Int64.repr 4096) sz); vm_compute in Bv; congruence). clear Bv.
  destruct b; [apply Null; exact (is_call_same _ CK)|]. symmetry in Bz. unfold Int64.ltu in Bz. destruct (zlt _ _) as [|Sz]; [discriminate Bz|]. clear Bz.
  change (Int64.unsigned (Int64.repr 4096)) with 4096 in Sz. pose proof (Int64.unsigned_range sz) as Sz0. apply p_skip.
  apply p_seq, p_assign. intros b o bf v2 v m1 El Ev C As.
  assert (L := lvalue_det _ _ _ _ _ _ _ _ _ _ _ El (proj2 (ev_sound wge m (known_mem n) le (known_rep _ _ U) (Evar _w_used tulong)) bused Ptrofs.zero Full (loc_used _ _))).
  destruct L as (-> & -> & ->). clear El.
  assert (Vv : v = Vlong (Int64.repr (n + 1))).
  { eapply value with (w := Vlong (Int64.repr (n + 1))) in Ev; [|exact U|cbn [ev fst]; rewrite Ln; assert (Cn : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7) by lia; each Cn; vm_compute; reflexivity].
    subst v2. assert (C' : Some (Vlong (Int64.repr (n + 1))) = Some v) by exact C. congruence. }
  subst v. clear Ev C v2. inv As.
  match goal with H : access_mode _ = By_value _ |- _ => injection H as <- end.
  match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => rename H into St end. unfold Mem.storev in St.
  destruct (zle _ _); [|discriminate St]. change (Ptrofs.unsigned Ptrofs.zero) with 0 in St.
  assert (U1 : Used m1 (n + 1)).
  { split; [lia|]. split; [exact (Mem.load_store_same _ _ _ _ _ _ St)|]. intros i Hi. rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ St) by (left; exact slots_used). apply U. lia. }
  assert (Same : forall i, Mem.loadbytes m1 bslots i 1 = Mem.loadbytes m bslots i 1) by (intros i; apply (Mem.loadbytes_store_other _ _ _ _ _ _ St); left; exact slots_used).
  apply p_skip, p_return. intros v2 v Ev C.
  destruct (slot_ptr n ltac:(lia)) as (o & Eo & Uo).
  eapply value with (w := Vptr bslots o) in Ev; [|exact U1|].
  2: { assert (Cn : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7) by lia. clear - Cn Eo. subst le. each Cn; vm_compute in Eo |- *; exact Eo. }
  subst v2. assert (C' : Some (Vptr bslots o) = Some v) by exact C. injection C' as <-. cbn [call_cont]. rewrite is_call_same by exact CK. apply p_ret.
  split.
  { intros [[b lo] len] [N O]. split.
    - split; [exact N|]. intros E. destruct (O E) as (n' & U' & L). exists (n + 1). split; [exact U1|]. rewrite (used_det _ _ _ U' U) in L. lia.
    - eapply Mem.store_unchanged_on; [exact St|]. intros i _ [X _]. congruence. }
  split; [exists (n + 1); exact U1|]. right. exists bslots, o. rewrite Uo. split; [reflexivity|].
  split; [exists (512 * n); lia|]. split; [change Ptrofs.max_unsigned with 18446744073709551615; lia|]. split; [split; [exact slots_used|]; intros _; exists (n + 1); split; [exact U1|lia]|].
  split.
  - intros [[b lo] len] [N O] b' z [<- X] [E Y]. destruct (O E) as (n' & U' & L). rewrite (used_det _ _ _ U' U) in L. lia.
  - intros i Hi. rewrite Same. apply U. lia.
Qed.

Lemma palloc_ok p sz m v m' : w_pool m p -> returns wge fd_palloc [p; Vlong sz] m v m' ->
  keeps w_own m m' /\ w_pool m' p /\
  (v = Vnullptr \/ exists b o, v = Vptr b o /\ Ptrofs.unsigned o + Int64.unsigned sz <= Ptrofs.max_unsigned /\
     w_own m' (b, Ptrofs.unsigned o, Int64.unsigned sz) /\
     (forall x, w_own m x -> apart x (b, Ptrofs.unsigned o, Int64.unsigned sz))).
Proof.
  intros P R. destruct (pcalloc_ok _ _ _ _ _ P R) as (X & Y & [Z|(b & o & E & _ & F & O & Ap & _)]); split; auto; split; auto. right. exists b, o. auto.
Qed.

Definition slot_alloc : Alloc wge fd_create fd_palloc fd_pcalloc.
Proof.
  refine (mkAlloc _ _ _ _ w_ready w_own w_pool own_store _ _ create_ok palloc_ok pcalloc_ok).
  - intros m p y ch b z v m' [n U] Y I S. exists n. exact (used_store _ _ _ _ _ _ _ _ Y I S U).
  - intros m y ch b z v m' [n U] Y I S. exists n. exact (used_store _ _ _ _ _ _ _ _ Y I S U).
Defined.

(** ** The initial memory *)

(** What an initialised variable gives. *)
Fixpoint data (b : block) (p : Z) (il : list init_data) : amem :=
  match il with
  | [] => mkA [] [] []
  | d :: il =>
      let r := data b (p + init_data_size d) il in
      match d with
      | Init_int8 n => mkA ((Mint8unsigned, b, p, Vint (Int.zero_ext 8 n)) :: cells r) (zones r) []
      | Init_int64 n => mkA ((Mint64, b, p, Vlong n) :: cells r) (zones r) []
      | Init_addrof s o => mkA ((Mint64, b, p, Vptr (blk s) o) :: cells r) (zones r) []
      | Init_space n => mkA (cells r) ((b, p, p + Z.max n 0) :: zones r) []
      | _ => r
      end
  end.
Definition var (i : ident) (il : list init_data) : amem := let r := data (blk i) 0 il in mkA (cells r) (zones r) [(blk i, 0, init_data_list_size il)].

Lemma data_ok m b il : forall p, Genv.load_store_init_data wge m b p il -> Rep m (data b p il).
Proof.
  induction il as [|d il IH]; intros p H; [split; constructor|]. cbn [data].
  destruct d; cbn [Genv.load_store_init_data init_data_size] in H |- *; destruct H as [H1 H2]; destruct (IH _ H2) as [C Z W]; try (split; assumption).
  - split; cbn [cells zones writ]; [constructor; [exact H1|assumption]|assumption|constructor].
  - split; cbn [cells zones writ]; [constructor; [exact H1|assumption]|assumption|constructor].
  - split; cbn [cells zones writ]; [assumption|constructor; [|assumption]|constructor]. unfold zone_ok. replace (p + Z.max z 0 - p) with (Z.max z 0) by lia.
    intros c q Q1 Q2 Q3. pose proof (size_chunk_pos c). apply H1; [lia|lia|exact Q3].
  - split; cbn [cells zones writ]; [constructor; [|assumption]|assumption|constructor]. destruct H1 as (b' & S & L). unfold blk. rewrite S. exact L.
Qed.

Definition join (a b : amem) : amem := mkA (cells a ++ cells b) (zones a ++ zones b) (writ a ++ writ b).
Lemma join_ok m a b : Rep m a -> Rep m b -> Rep m (join a b).
Proof. intros [A1 A2 A3] [B1 B2 B3]. split; apply Forall_app; auto. Qed.

(** A variable that is neither volatile nor read-only. *)
Definition var_of (i : ident) : amem :=
  match Genv.find_def wge (blk i) with
  | Some (Gvar (mkglobvar _ il false false)) => var i il
  | _ => mkA [] [] []
  end.
Definition used_vars : list ident := [_w_used; _w_slots; _w_conn; _w_log; _w_lctx; _w_hc; _w_ctx; _w_confs; _w_conf; _w_time; _ngx_http_core_module; _ngx_http_max_module; _ngx_cached_time;
  _w_closed; _w_rev; _w_wev; _w_pool; _w_buf; _w_bytes; _w_req; _w_req2; _w_hc2; _w_link1; _w_link2; _w_buf1; _w_lbuf; _w_lbytes; _ngx_posted_events;
  _w_req3; _w_conn2; _w_rev2; _w_buf2; _w_bytes2; _w_req4; _w_req5; _w_req6; _w_conn3; _w_rev3; _w_buf3; _w_bytes3; _w_rb1; _w_rbytes1; _w_rb2; _w_rbytes2;
  _w_hc3; _w_flink; _w_fbuf; _w_fbytes; _w_confs2; _w_conf2].
Definition amem0 : amem := fold_right (fun i => join (var_of i)) (mkA [] [] []) used_vars.

Lemma global_var (p : Clight.program) m b t il : Genv.init_mem p = Some m -> Genv.find_def (globalenv p) b = Some (Gvar (mkglobvar t il false false)) ->
  Mem.range_perm m b 0 (init_data_list_size il) Cur Writable /\ Genv.load_store_init_data (globalenv p) m b 0 il.
Proof. intros M D. destruct (Genv.init_mem_characterization_gen p M _ D) as (P & _ & L & _). split; [exact P|exact (L eq_refl)]. Qed.

Lemma var_ok m i : Genv.init_mem wprog = Some m -> Rep m (var_of i).
Proof.
  intros M. unfold var_of. destruct (Genv.find_def wge (blk i)) as [[|[t il [] []]]|] eqn:D; try (split; constructor).
  destruct (global_var wprog _ _ _ _ M D) as [P L].
  destruct (data_ok _ _ _ _ L) as [C Z _]. split; cbn [var cells zones writ]; [exact C|exact Z|]. constructor; [exact P|constructor].
Qed.
Lemma init_rep m : Genv.init_mem wprog = Some m -> Rep m amem0.
Proof. intros M. unfold amem0. induction used_vars; [split; constructor|]. apply join_ok; [apply var_ok; exact M|assumption]. Qed.

Fixpoint alignedb (p : Z) (il : list init_data) : bool :=
  match il with [] => true | d :: il => (p mod Genv.init_data_alignment d =? 0) && alignedb (p + init_data_size d) il end.
Definition addrsb (ge : genv) (il : list init_data) : bool :=
  forallb (fun d => match d with Init_addrof s _ => match Genv.find_symbol ge s with Some _ => true | None => false end | _ => true end) il.
Definition defb (ge : genv) (d : ident * globdef fundef type) : bool :=
  match snd d with Gvar v => alignedb 0 (gvar_init v) && addrsb ge (gvar_init v) | _ => true end.
Lemma mem_exists (p : Clight.program) : forallb (defb (globalenv p)) (prog_defs p) = true -> exists m, Genv.init_mem p = Some m.
Proof.
  intros Ok. apply Genv.init_mem_exists. intros i v H. pose proof (proj1 (forallb_forall _ _) Ok _ H) as D. unfold defb in D. cbn [snd] in D.
  apply andb_true_iff in D as [Al Ad]. split.
  - revert Al. generalize 0. clear. induction (gvar_init v) as [|d il IH]; intros p H; cbn in H |- *; [exact Logic.I|].
    apply andb_true_iff in H as [H1 H2]. split; [|exact (IH _ H2)]. apply Z.eqb_eq in H1. apply Z.mod_divide; [destruct d; discriminate|exact H1].
  - intros s o I. pose proof (proj1 (forallb_forall _ _) Ad _ I) as X. cbn in X.
    destruct (Genv.find_symbol _ s) eqn:F; [|discriminate X]. exists b. reflexivity.
Qed.
Lemma init_exists : exists m, Genv.init_mem wprog = Some m.
Proof. apply mem_exists. vm_compute. reflexivity. Qed.

(** ** The run *)

Definition bconn := Eval vm_compute in blk _w_conn.
Definition blog := Eval vm_compute in blk _w_log.
Definition blctx := Eval vm_compute in blk _w_lctx.
Definition conn : val := Vptr bconn Ptrofs.zero.
Definition the_log : val := Vptr blog Ptrofs.zero.
Definition the_lctx : val := Vptr blctx Ptrofs.zero.

Definition got (r : option (val * amem)) : option (block * Z) := match r with Some (Vptr b o, _) => Some (b, Ptrofs.unsigned o) | _ => None end.

Lemma run_ok : got (run wge 400 f_ngx_http_create_request [conn] amem0) = Some (bslots, 0).
Proof. vm_compute. reflexivity. Qed.

Lemma byte_zero m b i : Mem.load Mint8unsigned m b i = Some (Vint Int.zero) -> Mem.loadbytes m b i 1 = Some [Byte Byte.zero].
Proof.
  intros L. destruct (Mem.load_loadbytes _ _ _ _ _ L) as (l & B & D). change (size_chunk Mint8unsigned) with 1 in B. rewrite B. f_equal.
  pose proof (Mem.loadbytes_length _ _ _ _ _ B) as Len. destruct l as [|v [|]]; try discriminate Len.
  destruct v as [|x|]; cbn in D; try discriminate D. f_equal. f_equal.
  apply (f_equal (fun w => match w with Vint n => Int.unsigned n | _ => 0 end)) in D. cbn beta iota in D.
  pose proof (Byte.unsigned_range x) as Rx. change Byte.modulus with 256 in Rx.
  unfold decode_int, rev_if_be in D. destruct Archi.big_endian; cbn [rev app int_of_bytes] in D;
    rewrite Z.mul_0_l, Z.add_0_r, Int.zero_ext_mod, Int.unsigned_repr in D by (change Int.max_unsigned with 4294967295; change Int.zwordsize with 32; lia);
    change (two_p 8) with 256 in D; rewrite Z.mod_small in D by lia; change (Int.unsigned Int.zero) with 0 in D;
    apply Byte.same_if_eq; unfold Byte.eq; rewrite <- D; reflexivity.
Qed.

Lemma reads m ch b o v : Genv.init_mem wprog = Some m -> aload amem0 ch b o = Some v -> Mem.load ch m b o = Some v.
Proof. intros M. apply aload_sound. exact (init_rep _ M). Qed.

Theorem wit_entry m : Genv.init_mem wprog = Some m -> Entry w_ready w_own m conn the_log the_lctx.
Proof.
  intros M. split.
  - exists 0. split; [lia|]. split; [apply (reads _ _ _ _ _ M); vm_compute; reflexivity|]. intros i Hi. apply byte_zero.
    assert (Z := rep_z _ _ (init_rep _ M)). rewrite Forall_forall in Z. specialize (Z (bslots, 0, 32768)). cbn beta iota in Z.
    apply Z; [vm_compute; tauto|lia|cbn; lia|apply Z.divide_1_l].
  - split; discriminate.
  - split; discriminate.
  - split; discriminate.
  - unfold fits_in, conn, the_log, the_lctx. change (Ptrofs.unsigned Ptrofs.zero) with 0. change Ptrofs.max_unsigned with 18446744073709551615. lia.
  - intros b z [X _] [Y _]. pose proof (eq_trans (eq_sym X) Y) as D. discriminate D.
  - intros b z [X _] [Y _]. pose proof (eq_trans (eq_sym X) Y) as D. discriminate D.
  - intros b z [X _] [Y _]. pose proof (eq_trans (eq_sym X) Y) as D. discriminate D.
  - constructor; [|constructor]. split; [lia|]. split; [cbn; lia|]. eexists. split; [apply (reads _ _ _ _ _ M); vm_compute; reflexivity|reflexivity].
  - constructor; [|constructor]. split; [lia|]. split; [cbn; lia|]. eexists. split; [apply (reads _ _ _ _ _ M); vm_compute; reflexivity|reflexivity].
Qed.

(** From the initial memory, the call returns, and what it returns is a
    request. *)
Theorem wit_run : exists m b o m', Genv.init_mem wprog = Some m /\ returns wge (Internal f_ngx_http_create_request) [conn] m (Vptr b o) m'.
Proof.
  destruct init_exists as [m M]. pose proof run_ok as G. destruct (run _ _ _ _ _) as [[v a']|] eqn:R; [|discriminate G].
  destruct v; try discriminate G. destruct (run_returns _ _ _ _ _ _ _ _ (init_rep _ M) R) as (m' & _ & Rt). exists m, b, i, m'. split; [exact M|exact Rt].
Qed.

(** So [InitRun] is not empty, and it is one record. *)
Theorem init_run_exact i : InitRun wge i <-> i = SI.new_request.
Proof.
  split; [apply init_model|]. intros ->. destruct wit_run as (m & b & o & m' & M & R).
  pose proof (wit_entry _ M) as En.
  destruct (create_request_init _ _ _ _ _ slot_alloc _ _ _ _ _ _ wit_unit En R) as [X|(b' & o' & X & Q)]; [discriminate X|]. injection X as <- <-.
  exists fd_create, fd_palloc, fd_pcalloc, fd_destroy, slot_alloc, m, conn, the_log, the_lctx, b, o, m'.
  split; [exact wit_unit|]. split; [exact En|]. split; [exact R|exact Q].
Qed.
