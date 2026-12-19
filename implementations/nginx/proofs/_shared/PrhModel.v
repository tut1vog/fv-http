(** * ngx_http_process_request_headers (nginx-1.31.10): the model

    What one call of the read handler does, as a relation between the
    state of the request at the call, the record of what its callees did
    (their results), and the state after.  The C is
    [c/ngx_http_process_request_headers.c]; [Verif_prh.v] proves that it
    does what this relation says.  The properties of the vault's ideal are
    stated in [PrhProps.v] over the iterations of the loop described here.

    One iteration of [for (;;)]:
      - phase A, when [rc == NGX_AGAIN]: if the buffer is full,
        [ngx_http_alloc_large_header_buffer]; then
        [ngx_http_read_request_header];
      - phase B: [ngx_http_parse_header_line] and what follows from its
        result.
    The header parser's state is kept as the model of
    [Props_header] ([pm], with the hash over unbounded integers); the C
    fields hold it modulo 2^64. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross.
Local Open Scope Z_scope.

Definition NGX_ERROR : Z := -1.
Definition NGX_DECLINED : Z := -5.
Definition LOG_INFO : Z := 7.
Definition MAX_ERR_LEN : Z := 2048 - 300.   (* NGX_MAX_ERROR_STR - 300 *)

(** ** The record of the callees

    VST ghost state ([ghost_var gsh1 l g]): the calls of the callees whose
    result is not fixed by their arguments, in order, with their results.
    The function holds half of it and cannot write it; only the callees
    append. *)
Inductive logarg :=
  | LA0                                   (* no argument *)
  | LAS (s : list byte)                   (* "%*s": the bytes printed *)
  | LASX (s : list byte) (x : Z).         (* "%*s" and the "%02xd" byte *)

Inductive ev :=
  | EvAlloc (rv : Z) (b : val)            (* r->header_in after the call *)
  | EvRead (n : Z) (s : list byte)        (* the bytes appended to the buffer *)
  | EvLog (level : Z) (fmt : val) (a : logarg)
  | EvFinalize (rc : Z)
  | EvClose (rc : Z)
  | EvPush (p : val)                      (* ngx_list_push on headers_in.headers *)
  | EvPnalloc (q : val)
  | EvProcHeader (rl : Z) (rc : Z)        (* r->request_length it is given *)
  | EvProcRequest
  | EvRunPosted.

(** ** The state *)

(** [r->header_in]: [*b_ptr = {pos, last, start, end}], the bytes
    [start .. last) are [b_bs], [last .. end) hold [b_tl]. *)
Record bf := BF { b_ptr : val; b_base : val; b_cap : Z; b_bs : list byte; b_tl : list val;
                  b_pos : Z }.
Definition b_last (B : bf) : Z := Zlength (b_bs B).

(** The parser's fields of [*r] that are not its model: invalid_header and
    the four pointers, as C values. *)
Record pf := PF { p_inv : val; p_hns : val; p_hne : val; p_hvs : val; p_hve : val }.

(** The core server configuration [r->srv_conf[ctx_index]]: max_headers,
    ignore_invalid_headers, underscores_in_headers. *)
Record cf := CF { c_sc : val; c_confs : list val; c_cscf : val; c_mx : Z; c_ig : Z; c_au : Z }.

(** A header stored in [r->headers_in.headers]. *)
Record el := EL { e_p : val; e_hash : Z; e_klen : Z; e_kp : val; e_vlen : Z; e_vp : val;
                  e_lk : val; e_lkb : list byte; e_next : val }.

(** What the handlers of [ngx_http_headers_in] read and write in [*r]
    (nginx/ngx_http_header_handler_pt-ideal): the 31 [ngx_table_elt_t *]
    fields host .. cookie of [r->headers_in] ([h_sl], in their order),
    [headers_in.server] ([h_sn] bytes at [h_sd]), [connection_type], the
    flags msie .. konqueror ([h_fl], in their order), [r->http_version],
    [r->port], and the pool copies a handler made ([h_px]: address and
    bytes; ngx_http_validate_host's lowercase host). *)
Record hs := HS { h_sl : list val; h_sn : Z; h_sd : val; h_ct : val; h_fl : list int;
                  h_hv : Z; h_port : val; h_px : list (val * list val) }.

Record rs := RS {
  s_buf : bf; s_m : pm; s_pf : pf;
  s_rl : Z;                (* request_length *)
  s_cnt : Z;               (* headers_in.count *)
  s_ling : val; s_hst : val;
  s_lv : reptype tlist;    (* headers_in.headers *)
  s_cf : cf;
  s_els : list el;
  s_h : hs;                (* the handlers' fields of *r *)
  s_ob : list bf }.        (* the earlier header buffers (hc->busy): their bytes *)

(** What does not change: the request, connection and event, the main
    configuration, the pool, the core module's index, the known-header
    table ([g_tbl], the model of [cmcf->headers_in_hash]) and the
    [ngx_http_header_t] its values point to (address, name, offset,
    handler), the globals.  Two models of memory this unit does not
    hold, read only by ngx_http_alloc_large_header_buffer: [g_ls v], the
    [large_client_header_buffers.size] of the core server configuration at
    address [v] (the configuration is not written while requests run),
    and [g_fr], the lengths of the buffers [hc->free] holds when the
    handler is called (nothing adds to [hc->free] before the request ends:
    ngx_http_set_keepalive, ngx_http_request.c:3387-3403).  [g_cfs]: the
    configured servers' configurations as this unit sees them (each
    server's srv_conf array and core server configuration), among which
    the Host handler, through ngx_http_set_virtual_server, may switch
    [r->srv_conf]. *)
Record gl := GL { g_r : val; g_c : val; g_rev : val; g_lg : val; g_ct : val;
                  g_mc : val; g_mconfs : list val;
                  g_cmcf : val; g_pool : val; g_ci : Z; g_tbl : table val;
                  g_hh : list (val * (val * val) * Z * val); g_gv : globals;
                  g_sh : share; g_ls : val -> Z; g_fr : list Z; g_cfs : list cf }.

(** ** Updates *)

Definition set_buf B S := RS B (s_m S) (s_pf S) (s_rl S) (s_cnt S) (s_ling S) (s_hst S) (s_lv S) (s_cf S) (s_els S) (s_h S) (s_ob S).
Definition set_par m p S := RS (s_buf S) m p (s_rl S) (s_cnt S) (s_ling S) (s_hst S) (s_lv S) (s_cf S) (s_els S) (s_h S) (s_ob S).
Definition set_rl x S := RS (s_buf S) (s_m S) (s_pf S) x (s_cnt S) (s_ling S) (s_hst S) (s_lv S) (s_cf S) (s_els S) (s_h S) (s_ob S).
Definition set_cnt x S := RS (s_buf S) (s_m S) (s_pf S) (s_rl S) x (s_ling S) (s_hst S) (s_lv S) (s_cf S) (s_els S) (s_h S) (s_ob S).
Definition set_ling x S := RS (s_buf S) (s_m S) (s_pf S) (s_rl S) (s_cnt S) x (s_hst S) (s_lv S) (s_cf S) (s_els S) (s_h S) (s_ob S).
Definition set_hst x S := RS (s_buf S) (s_m S) (s_pf S) (s_rl S) (s_cnt S) (s_ling S) x (s_lv S) (s_cf S) (s_els S) (s_h S) (s_ob S).
Definition set_lv x S := RS (s_buf S) (s_m S) (s_pf S) (s_rl S) (s_cnt S) (s_ling S) (s_hst S) x (s_cf S) (s_els S) (s_h S) (s_ob S).
Definition set_cf x S := RS (s_buf S) (s_m S) (s_pf S) (s_rl S) (s_cnt S) (s_ling S) (s_hst S) (s_lv S) x (s_els S) (s_h S) (s_ob S).
Definition set_els x S := RS (s_buf S) (s_m S) (s_pf S) (s_rl S) (s_cnt S) (s_ling S) (s_hst S) (s_lv S) (s_cf S) x (s_h S) (s_ob S).
Definition set_h x S := RS (s_buf S) (s_m S) (s_pf S) (s_rl S) (s_cnt S) (s_ling S) (s_hst S) (s_lv S) (s_cf S) (s_els S) x (s_ob S).
Definition set_ob x S := RS (s_buf S) (s_m S) (s_pf S) (s_rl S) (s_cnt S) (s_ling S) (s_hst S) (s_lv S) (s_cf S) (s_els S) (s_h S) x.

Definition set_next (nx : val) (E : el) : el :=
  EL (e_p E) (e_hash E) (e_klen E) (e_kp E) (e_vlen E) (e_vp E) (e_lk E) (e_lkb E) nx.

(** ** What the handlers of [ngx_http_headers_in] see and may change

    (nginx/ngx_http_header_handler_pt-ideal.)  The [ngx_table_elt_t *]
    fields of [r->headers_in]: [host] at byte 64 of [ngx_http_headers_in_t]
    (after the list, 56 bytes, and [count]), then one every 8 bytes up to
    [cookie], 31 in all. *)
#[export] Instance el_inh : Inhabitant el := EL nullval 0 0 nullval 0 nullval nullval [] nullval.

Definition slot_off (i : Z) : Z := 64 + 8 * i.
Definition is_slot (off : Z) : Prop := exists i, 0 <= i < 31 /\ off = slot_off i.

(** The list at [v] (ngx_http_request.h: [next] links the lines of one
    name): the elements [js] of [els] (indices), each one's [next] the
    following one's address, the last's NULL. *)
Fixpoint chain_at (els : list el) (v : val) (js : list Z) : Prop :=
  match js with
  | [] => v = nullval
  | j :: js' => 0 <= j < Zlength els /\ e_p (Znth j els) = v /\
                chain_at els (e_next (Znth j els)) js'
  end.

(** Every field heads such a list, and no element is in two of them. *)
Definition chains_ok (els : list el) (sl : list val) : Prop :=
  Zlength sl = 31 /\
  exists jss : list (list Z), Zlength jss = 31 /\
    (forall i, 0 <= i < 31 -> chain_at els (Znth i sl) (Znth i jss)) /\ NoDup (concat jss).

(** [n] bytes at [p] lie in the bytes [start .. last) of the buffer [B]. *)
Definition in_buf (B : bf) (p : val) (n : Z) : Prop :=
  exists a, 0 <= a /\ 0 <= n /\ a + n <= b_last B /\ p = offset_val a (b_base B).

(** The key and the value of each element lie in one of the buffers [Bs]
    (the header buffer and the earlier ones, hc->busy). *)
Definition loc_ok (Bs : list bf) (els : list el) : Prop :=
  Forall (fun E => exists B, In B Bs /\ in_buf B (e_kp E) (e_klen E) /\
                             in_buf B (e_vp E) (e_vlen E)) els.

Definition hinv_els (S : rs) (els : list el) : Prop :=
  chains_ok els (h_sl (s_h S)) /\ loc_ok (s_buf S :: s_ob S) els /\
  Zlength (h_fl (s_h S)) = 7 /\ 0 <= h_sn (s_h S) <= Int64.max_unsigned /\
  0 <= h_hv (s_h S) <= Int64.max_unsigned.
Definition hinv (S : rs) : Prop := hinv_els S (s_els S).

(** What a handler called with [offset = off] may change of the fields:
    the field at [off] and [headers_in.host] (ngx_http_process_host
    ignores [offset]), [server], [connection_type], the flags, [port];
    the pool copies only grow; [http_version] stays. *)
Definition h_ok (off : Z) (H H' : hs) : Prop :=
  Zlength (h_sl H') = 31 /\ Zlength (h_fl H') = 7 /\
  (forall i, 0 <= i < 31 -> i <> 0 -> slot_off i <> off -> Znth i (h_sl H') = Znth i (h_sl H)) /\
  h_hv H' = h_hv H /\ exists px, h_px H' = h_px H ++ px.

(** NGX_OK from the handler at [off] called on [E], the last element of
    [S], [els0] the ones before: only the [next] fields of the elements,
    the configuration and the fields [h_ok] allows have changed, and the
    lists are lists again. *)
Definition h_step (off : Z) (S : rs) (els0 : list el) (E : el) (S' : rs) : Prop :=
  exists els0' nx H' C,
    S' = set_h H' (set_cf C (set_els (els0' ++ [set_next nx E]) S)) /\
    map (set_next nullval) els0' = map (set_next nullval) els0 /\
    h_ok off (s_h S) H' /\ hinv S'.

Definition set_pos k B := BF (b_ptr B) (b_base B) (b_cap B) (b_bs B) (b_tl B) k.

(** ** The parser *)

(** The client's request: [r->upstream == NULL]. *)
Definition prun (au : Z) (s : list byte) (pos : Z) (m : pm) : out :=
  parse (negb (au =? 0)) false (bytes s) pos m.

Definition parse_of (S : rs) : out :=
  prun (c_au (s_cf S)) (b_bs (s_buf S)) (b_pos (s_buf S)) (s_m S).

Definition optz (o : option Z) : Z := match o with Some z => z | None => 0 end.

(** A C pointer field and the model's offset. *)
Definition ptr_at (base : val) (o : option Z) (v : val) : Prop :=
  match o with Some k => v = offset_val k base | None => True end.

Definition pf_rel (base : val) (m : pm) (p : pf) : Prop :=
  ptr_at base (hns m) (p_hns p) /\ ptr_at base (hne m) (p_hne p) /\
  ptr_at base (hvs m) (p_hvs p) /\ ptr_at base (hve m) (p_hve p) /\
  match inv m with Some z => p_inv p = Vint (Int.repr z) | None => True end.

(** The C fields after the call: those the call set, else the old ones. *)
Definition opt_ptr' (base : val) (o : option Z) (v0 : val) : val :=
  match o with Some k => offset_val k base | None => v0 end.
Definition opt_int' (o : option Z) (v0 : val) : val :=
  match o with Some z => Vint (Int.repr z) | None => v0 end.
Definition pf_after (base : val) (m : pm) (p : pf) : pf :=
  PF (opt_int' (inv m) (p_inv p)) (opt_ptr' base (hns m) (p_hns p))
     (opt_ptr' base (hne m) (p_hne p)) (opt_ptr' base (hvs m) (p_hvs p))
     (opt_ptr' base (hve m) (p_hve p)).

(** The line: where the parser saw its first byte. *)
Definition line_start (m : pm) : Z := optz (hns m).

(** The first byte of the buffer not yet counted into [r->request_length]:
    [b->pos] between lines, the line's first byte inside one. *)
Definition cs (S : rs) : Z :=
  match st (s_m S) with SStart => b_pos (s_buf S) | _ => line_start (s_m S) end.

(** [r->request_length] stays non-negative and cannot overflow while the
    rest of the buffer is counted into it. *)
Definition rlok (S : rs) : Prop :=
  0 <= s_rl S /\ cs S <= b_pos (s_buf S) /\
  s_rl S + (b_cap (s_buf S) - cs S) <= Int64.max_signed.

(** State after the parser returned NGX_OK (LF at [k]): [b->pos = k + 1],
    [r->state = sw_start]; then request_length grows by the bytes of the
    line. *)
Definition parsed (S : rs) (k : Z) (m1 : pm) : rs :=
  set_par (set_st SStart m1) (pf_after (b_base (s_buf S)) m1 (s_pf S))
    (set_buf (set_pos (k + 1) (s_buf S)) S).

Definition done_state (S : rs) (k : Z) (m1 : pm) : rs :=
  set_rl (s_rl S + (k + 1 - line_start m1)) (parsed S k m1).

(** After NGX_HTTP_PARSE_HEADER_DONE: the same, but [header_hash] and
    [lowcase_index] are not stored. *)
Definition parsedH (S : rs) (k : Z) (m1 : pm) : rs :=
  let m := s_m S in
  set_par (PM SStart (hsh m) (idx m) (lc m1) (inv m1) (hns m1) (hne m1) (hvs m1) (hve m1))
    (pf_after (b_base (s_buf S)) m1 (s_pf S)) (set_buf (set_pos (k + 1) (s_buf S)) S).

(** After NGX_HTTP_PARSE_INVALID_HEADER: [b->pos], [r->state],
    [header_hash], [lowcase_index] are not stored. *)
Definition parsedI (S : rs) (m1 : pm) : rs :=
  let m := s_m S in
  set_par (PM (st m) (hsh m) (idx m) (lc m1) (inv m1) (hns m1) (hne m1) (hvs m1) (hve m1))
    (pf_after (b_base (s_buf S)) m1 (s_pf S)) S.

(** State after NGX_AGAIN: [b->pos = b->last]. *)
Definition again_state (S : rs) (m1 : pm) : rs :=
  set_par m1 (pf_after (b_base (s_buf S)) m1 (s_pf S))
    (set_buf (set_pos (b_last (s_buf S)) (s_buf S)) S).

(** The state after the parser, for each result. *)
Definition after (S : rs) (o : out) : rs :=
  match o with
  | OAgain m1 => again_state S m1
  | ODone k m1 => parsed S k m1
  | OHDone k m1 => parsedH S k m1
  | OInval m1 => parsedI S m1
  end.

(** Skipped: invalid_header and ignore_invalid_headers. *)
Definition skip (S : rs) (m1 : pm) : bool :=
  match inv m1 with Some z => negb (z =? 0) && negb (c_ig (s_cf S) =? 0) | None => false end.

(** The name and the value of a line (offsets [a, b) and [c, d)). *)
Definition name_of (S : rs) (m1 : pm) : list byte :=
  sublist (optz (hns m1)) (optz (hne m1)) (b_bs (s_buf S)).

Definition lowb (s : list byte) : list byte := map (fun c => Byte.repr (tolower (Byte.unsigned c))) s.

(** The element filled for the line, before a handler sees it. *)
Definition elt_of (S : rs) (m1 : pm) (p q nx : val) : el :=
  let base := b_base (s_buf S) in
  let a := optz (hns m1) in let b := optz (hne m1) in
  let c := optz (hvs m1) in let d := optz (hve m1) in
  EL p (hsh m1 mod 2 ^ 64) (b - a) (offset_val a base) (d - c) (offset_val c base) q
     (lowb (name_of S m1)) nx.

(** The buffer after [h->key.data[h->key.len] = '\0'] and
    [h->value.data[h->value.len] = '\0']. *)
Definition nul_bufs (S : rs) (m1 : pm) : list byte :=
  upd_Znth (optz (hve m1)) (upd_Znth (optz (hne m1)) (b_bs (s_buf S)) Byte.zero) Byte.zero.

Definition stored_state (S : rs) (m1 : pm) (lv : reptype tlist) (E : el) : rs :=
  set_els (s_els S ++ [E]) (set_lv lv (set_cnt (s_cnt S + 1)
    (set_buf (BF (b_ptr (s_buf S)) (b_base (s_buf S)) (b_cap (s_buf S)) (nul_bufs S m1)
                 (b_tl (s_buf S)) (b_pos (s_buf S))) S))).

(** [ngx_hash_find] on the model of the table: the value or NULL. *)
Definition find_val (G : gl) (key : Z) (s : list byte) : val :=
  match hash_find val (g_tbl G) key (bytes s) with Some v => v | None => nullval end.

Fixpoint hh_info (l : list (val * (val * val) * Z * val)) (v : val) : option (Z * val) :=
  match l with
  | [] => None
  | (p, _, off, f) :: l' => if eq_dec p v then Some (off, f) else hh_info l' v
  end.

(** ** Phase A: the buffer is full, or more bytes are needed *)

Definition full (S : rs) : Prop := b_pos (s_buf S) = b_cap (s_buf S).

Definition offset_in (base v : val) (a : Z) : Prop := v = offset_val a base.

(** The logs of the NGX_DECLINED branch. *)
Definition decl_logs (G : gl) (S : rs) (a : Z) : list ev :=
  let B := s_buf S in
  if eq_dec (p_hns (s_pf S)) nullval
  then [EvLog LOG_INFO (g_gv G _ngx_fmt_too_large) LA0]
  else [EvLog LOG_INFO (g_gv G _ngx_fmt_too_long)
          (LAS (sublist a (a + Z.min (b_cap B - a) MAX_ERR_LEN) (b_bs B)))].

(** Keep only the pointers the parser's state needs ([good]). *)
Definition trim (m : pm) : pm :=
  match st m with
  | SStart | SIgnore => PM (st m) (hsh m) (idx m) (lc m) (inv m) None None None None
  | SName => PM (st m) (hsh m) (idx m) (lc m) (inv m) (hns m) None None None
  | SSpBefore => PM (st m) (hsh m) (idx m) (lc m) (inv m) (hns m) (hne m) None None
  | SValue => PM (st m) (hsh m) (idx m) (lc m) (inv m) (hns m) (hne m) (hvs m) None
  | SSpAfter | SAlmost => m
  | SHAlmost => PM (st m) (hsh m) (idx m) (lc m) (inv m) (hns m) None None (hve m)
  end.

Definition shift_o (a : Z) (o : option Z) : option Z :=
  match o with Some k => Some (k - a) | None => None end.
Definition shift (a : Z) (m : pm) : pm :=
  PM (st m) (hsh m) (idx m) (lc m) (inv m) (shift_o a (hns m)) (shift_o a (hne m))
     (shift_o a (hvs m)) (shift_o a (hve m)).

(** [ngx_http_alloc_large_header_buffer(r, 0)] returned NGX_OK: the new
    buffer [B'] (its [ngx_buf_t] at [b']).  With [r->state == 0] the
    buffer is taken empty; otherwise the bytes [old .. pos) of the line are
    copied to its start and the parser's pointers relocated
    (nginx/ngx_http_alloc_large_header_buffer-ideal, post-state-zero,
    post-copy, post-relocate).  The pointers the state does not need are
    anything after the call.  [s_rl S + b_cap B' <= Int64.max_signed] is
    an assumption on the callee: the alloc ideal bounds the large buffers by
    the configuration (their size and number) but says nothing of
    [r->request_length], so this bound is an adapter debt. *)
Definition alloc_ok (S : rs) (S' : rs) : Prop :=
  let B := s_buf S in let m := s_m S in let B' := s_buf S' in
  isptr (b_ptr B') /\ isptr (b_base B') /\ 0 < b_cap B' <= Int64.max_signed /\ Zlength (b_tl B') = b_cap B' - b_last B' /\
  s_rl S' = s_rl S /\ s_cnt S' = s_cnt S /\ s_ling S' = s_ling S /\ s_hst S' = s_hst S /\
  s_lv S' = s_lv S /\ s_cf S' = s_cf S /\ s_els S' = s_els S /\
  s_rl S + b_cap B' <= Int64.max_signed /\
  match st m with
  | SStart => b_bs B' = [] /\ b_pos B' = 0 /\ s_m S' = trim m /\ s_pf S' = s_pf S
  | _ => let a := line_start m in
       b_bs B' = sublist a (b_pos B) (b_bs B) /\ b_pos B' = b_pos B - a /\
       s_m S' = shift a (trim m) /\ p_inv (s_pf S') = p_inv (s_pf S) /\
       pf_rel (b_base B') (s_m S') (s_pf S')
  end.

(** The buffer NGX_OK gives: a new one of the current
    [large_client_header_buffers.size] bytes, or one [hc->free] held
    (nginx/ngx_http_alloc_large_header_buffer-ideal: the cases of [final]
    with [c_size c] and with [fr_len fr] bytes). *)
Definition alloc_cap (G : gl) (S S' : rs) : Prop :=
  b_cap (s_buf S') = g_ls G (c_cscf (s_cf S)) \/ In (b_cap (s_buf S')) (g_fr G).

(** [ngx_http_read_request_header(r)] returned [n] after appending [nb]
    (nginx/ngx_http_read_request_header-ideal: post-pending, post-read,
    post-again, post-result). *)
Definition read_ok (S : rs) (n : Z) (nb : list byte) (S' : rs) : Prop :=
  let B := s_buf S in let B' := s_buf S' in
  b_ptr B' = b_ptr B /\ b_base B' = b_base B /\ b_cap B' = b_cap B /\ b_pos B' = b_pos B /\
  Zlength (b_tl B') = b_cap B' - b_last B' /\
  s_m S' = s_m S /\ s_pf S' = s_pf S /\ s_rl S' = s_rl S /\ s_cnt S' = s_cnt S /\
  s_ling S' = s_ling S /\ s_hst S' = s_hst S /\ s_lv S' = s_lv S /\ s_cf S' = s_cf S /\
  s_els S' = s_els S /\
  if b_pos B <? b_last B
  then n = b_last B - b_pos B /\ nb = [] /\ S' = S
  else (n = NGX_AGAIN /\ nb = [] /\ b_bs B' = b_bs B) \/ n = NGX_ERROR \/
       (1 <= n <= b_cap B - b_last B /\ Zlength nb = n /\ b_bs B' = b_bs B ++ nb).

(** The result of an iteration: the next one, with [rc == NGX_AGAIN] or
    [NGX_OK], or the end of the loop with the request alive (waiting for
    more bytes) or handed to a callee that ended it. *)
Inductive result := RNext (again : bool) (S : rs) | RAlive (S : rs) | RGone.

Inductive pa (G : gl) : rs -> list ev -> result + rs -> Prop :=
  | PA_alloc_err S :
      full S -> pa G S [EvAlloc NGX_ERROR (b_ptr (s_buf S)); EvClose 500] (inl RGone)
  | PA_alloc_decl S a :
      full S ->
      (p_hns (s_pf S) = nullval \/ (0 <= a <= b_pos (s_buf S) /\
                                    p_hns (s_pf S) = offset_val a (b_base (s_buf S)))) ->
      (st (s_m S) <> SStart -> a = line_start (s_m S)) ->
      pa G S (EvAlloc NGX_DECLINED (b_ptr (s_buf S)) :: decl_logs G S a ++ [EvFinalize 494])
         (inl RGone)
  | PA_read S S1 e n nb S2 :
      ((~ full S /\ e = [] /\ S1 = S) \/
       (full S /\ alloc_ok S S1 /\ e = [EvAlloc NGX_OK (b_ptr (s_buf S1))])) ->
      read_ok S1 n nb S2 ->
      pa G S (e ++ [EvRead n nb])
         (if n =? NGX_AGAIN then inl (RAlive S2) else if n =? NGX_ERROR then inl RGone
          else inr S2).

(** ** Phase B: the parser's result *)

Inductive pb (G : gl) : rs -> list ev -> option el -> result -> Prop :=
  | PB_skip S k m1 :
      parse_of S = ODone k m1 -> skip S m1 = true ->
      pb G S [EvLog LOG_INFO (g_gv G _ngx_fmt_invalid)
                (LAS (sublist (optz (hns m1)) (optz (hve m1)) (b_bs (s_buf S))))]
         None (RNext false (done_state S k m1))
  | PB_too_many S k m1 :
      parse_of S = ODone k m1 -> skip S m1 = false -> c_mx (s_cf S) <= s_cnt S ->
      pb G S [EvLog LOG_INFO (g_gv G _ngx_fmt_too_many) LA0; EvFinalize 494] None RGone
  | PB_push_fail S k m1 :
      parse_of S = ODone k m1 -> skip S m1 = false -> s_cnt S < c_mx (s_cf S) ->
      pb G S [EvPush nullval; EvClose 500] None RGone
  | PB_low_fail S k m1 p :
      parse_of S = ODone k m1 -> skip S m1 = false -> s_cnt S < c_mx (s_cf S) ->
      p <> nullval ->
      pb G S [EvPush p; EvPnalloc nullval; EvClose 500] None RGone
  | PB_stored S k m1 p q lv E hev r :
      parse_of S = ODone k m1 -> skip S m1 = false -> s_cnt S < c_mx (s_cf S) ->
      p <> nullval -> q <> nullval ->
      E = elt_of S m1 p q Vundef ->
      hev = [] ->
      (match find_val G (e_hash E) (e_lkb E) with
       | Vptr _ _ as hh =>
           exists off f, hh_info (g_hh G) hh = Some (off, f) /\
             (r = RGone \/
              exists S', h_step off (stored_state (done_state S k m1) m1 lv E)
                           (s_els (done_state S k m1)) E S' /\ r = RNext false S')
       | _ => r = RNext false (stored_state (done_state S k m1) m1 lv E)
       end) ->
      pb G S ([EvPush p; EvPnalloc q] ++ hev) (Some E) r
  | PB_done S k m1 rc :
      parse_of S = OHDone k m1 ->
      pb G S ([EvProcHeader (s_rl S + (k + 1 - line_start m1)) rc] ++ (if rc =? 0 then [EvProcRequest] else [])) None RGone
  | PB_again S m1 :
      parse_of S = OAgain m1 -> pb G S [] None (RNext true (again_state S m1))
  | PB_inval S m1 a d :
      parse_of S = OInval m1 -> hns m1 = Some a -> hve m1 = Some d ->
      pb G S [EvLog LOG_INFO (g_gv G _ngx_fmt_invalid_x)
                (LASX (sublist a d (b_bs (s_buf S))) (Byte.unsigned (Znth d (b_bs (s_buf S)))));
              EvFinalize 400] None RGone.

(** ** Iterations *)

(** One iteration: the state at the loop head, [rc == NGX_AGAIN] there,
    the events of phase A, the state the parser ran on (if it ran), the
    events after, the element stored (if one was), the result. *)
Record itr := IT { i_S : rs; i_a : bool; i_e1 : list ev; i_mid : option rs;
                   i_e2 : list ev; i_el : option el; i_r : result }.

Definition iter_ok (G : gl) (it : itr) : Prop :=
  match i_mid it with
  | None => i_a it = true /\ pa G (i_S it) (i_e1 it) (inl (i_r it)) /\ i_e2 it = [] /\
            i_el it = None
  | Some S2 => (if i_a it then pa G (i_S it) (i_e1 it) (inr S2)
                else i_e1 it = [] /\ S2 = i_S it) /\
               pb G S2 (i_e2 it) (i_el it) (i_r it)
  end.

Definition it_evs (it : itr) : list ev := i_e1 it ++ i_e2 it.

(** The iterations from the state [S] with [rc == NGX_AGAIN] iff [a],
    ending with [fin]. *)
Fixpoint chain (G : gl) (S : rs) (a : bool) (its : list itr) (fin : result) : Prop :=
  match its with
  | [] => fin = RNext a S
  | it :: rest => i_S it = S /\ i_a it = a /\ iter_ok G it /\
      match i_r it with
      | RNext a' S' => chain G S' a' rest fin
      | r => rest = [] /\ fin = r
      end
  end.

Definition evs_of (its : list itr) : list ev := concat (map it_evs its).

Lemma chain_snoc G S a its S' a' it fin :
  chain G S a its (RNext a' S') -> i_S it = S' -> i_a it = a' -> iter_ok G it ->
  (match i_r it with RNext a'' S'' => fin = RNext a'' S'' | r => fin = r end) ->
  chain G S a (its ++ [it]) fin.
Proof.
  revert S a. induction its as [|it0 its IH]; intros S a H E1 E2 Hok Hf; simpl in *.
  - injection H as -> ->. split; auto. split; auto. split; auto.
    destruct (i_r it); auto.
  - destruct H as (H1 & H2 & H3 & H4). split; auto. split; auto. split; auto.
    destruct (i_r it0); try (destruct H4; discriminate).
    apply IH; auto.
Qed.

Lemma evs_of_snoc its it : evs_of (its ++ [it]) = evs_of its ++ it_evs it.
Proof. unfold evs_of. rewrite map_app, concat_app. simpl. rewrite app_nil_r. reflexivity. Qed.
