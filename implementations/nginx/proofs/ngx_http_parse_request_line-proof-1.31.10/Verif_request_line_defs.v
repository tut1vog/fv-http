(** * VST proof of ngx_http_parse_request_line (nginx-1.31.10), part 1:
    the contract, the pieces of the Clight AST, lemmas and tactics.

    The C code is [c/ngx_http_parse_request_line.c] (restructured without
    [goto]; byte-wise [ngx_str3_cmp] ... [ngx_str9cmp]).  The body of the
    loop is a [switch] over 27 states.  Each state is verified by a lemma of
    its own about its part of the AST, in [Verif_request_line_a.v] ..
    [_d.v] and, for [sw_method], [Verif_request_line_m.v] .. [_m3.v];
    [Verif_request_line.v] puts them together. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecRequestLine VerifLib ngx_http_parse_request_line.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation tbuf := (Tstruct _ngx_buf_s noattr).
(** [data_at] with explicit [CompSpecs]: inference fails under [EX]. *)
Notation dat := (@data_at CompSpecs).

Definition vl (z : Z) : val := Vlong (Int64.repr z).
Definition vs (z : Z) : val := Vint (Int.repr z).
(** A field that is written ([Some]) or keeps its value [v0]. *)
Definition opt_l (o : option Z) (v0 : val) : val :=
  match o with Some z => vl z | None => v0 end.

(** ** The contract *)

(** The values, before the call, of the fields of [*r] that the function
    only writes: [http_version], [http_protocol.len] (never written), the
    four flags, and the pointers that are [PKeep] in the model. *)
Record fixed := Fx {
  f_ver : val; f_hplen : val; f_hp : val;
  f_cx : val; f_qu : val; f_pl : val; f_em : val;
  f_us : val; f_ue : val; f_ux : val; f_as : val; f_rs : val; f_re : val; f_me : val;
  f_ss : val; f_se : val; f_hs : val; f_he : val
}.

(** A pointer field: its old value, NULL, or an address in the buffer. *)
Definition pval (p : pv) (v0 buf : val) : val :=
  match p with PKeep => v0 | PNull => nullval | PAt z => offset_val z buf end.
(** A flag: 1 once it is set, else its old value. *)
Definition fval (f : bool) (v0 : val) : val := if f then vs 1 else v0.

(** [*r], with [r->state = stv], [r->http_version = verv] and the other
    fields from the model state [m]. *)
Definition req_rep (fx : fixed) (buf : val) (stv verv : val) (m : st) : reptype treq :=
  (vl (s_method m), (verv, ((f_hplen fx, pval (s_hp m) (f_hp fx) buf),
  (fval (s_cx m) (f_cx fx), (fval (s_qu m) (f_qu fx),
  (fval (s_pl m) (f_pl fx), (fval (s_em m) (f_em fx),
  (stv,
  (pval (s_us m) (f_us fx) buf, (pval (s_ue m) (f_ue fx) buf,
  (pval (s_ux m) (f_ux fx) buf, (pval (s_as m) (f_as fx) buf,
  (pval (s_rs m) (f_rs fx) buf, (pval (s_re m) (f_re fx) buf,
  (pval (s_me m) (f_me fx) buf,
  (pval (s_ss m) (f_ss fx) buf, (pval (s_se m) (f_se fx) buf,
  (pval (s_hs m) (f_hs fx) buf, (pval (s_he m) (f_he fx) buf,
  (vs (s_minor m), vs (s_major m))))))))))))))))))))).

(** The static [usual] table. *)
Definition usual_vals : list val := map (fun z => Vint (Int.repr z)) usual_tbl.

(** The initializer of [usual] in the C is [usual_tbl]. *)
Lemma usual_init :
  map (fun i => match i with Init_int32 x => Int.unsigned x | _ => -1 end) (gvar_init v_usual)
  = usual_tbl.
Proof. reflexivity. Qed.

Definition res_of (s : list byte) (pos : Z) (m0 : st) : result := parse (bytes s) pos m0.

(** Contract.  [buf .. buf + |s|) is readable, [b->pos = buf + pos],
    [b->last = buf + |s|]; [*r] and [*b] are writable.
    [buf .. buf + cap) is the allocated part of the buffer ([cap > 0]); the
    bytes after [b->last] need not be initialised and are not read.
    [m0] holds the fields of [*r] the function may read; [safe] is what it
    needs from them (see SpecRequestLine.v): 16-bit version numbers, in
    [sw_method] a [request_start] in the buffer before [b->pos], in the host
    states CONNECT or a [schema_end] in the buffer, in [sw_almost_done] one
    byte consumed, and [request_end] NULL or in the buffer.  All other
    fields may hold anything ([fx]).
    Postcondition: the result, [b->pos] and every field of [*r] are those of
    [parse]; the buffer and the table are unchanged. *)
Definition ngx_http_parse_request_line_spec :=
 DECLARE _ngx_http_parse_request_line
  WITH shr : share, shb : share, shs : share, shu : share,
       r : val, b : val, buf : val, s : list byte, cap : Z, pos : Z,
       m0 : st, fx : fixed, gv : globals
  PRE [ tptr treq, tptr tbuf ]
    PROP (writable_share shr; writable_share shb; readable_share shs; readable_share shu;
          0 <= pos <= Zlength s; Zlength s <= cap; 0 < cap;
          safe (Zlength s) pos m0)
    PARAMS (r; b)
    GLOBALS (gv)
    SEP (data_at shr treq (req_rep fx buf (vl (sst_code (s_q m0))) (f_ver fx) m0) r;
         data_at shb tbuf (offset_val pos buf, offset_val (Zlength s) buf) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
         memory_block shs (cap - Zlength s) (offset_val (Zlength s) buf);
         data_at shu (tarray tuint 8) usual_vals (gv _usual))
  POST [ tlong ]
    PROP ()
    RETURN (vl (r_rc (res_of s pos m0)))
    SEP (data_at shr treq
           (req_rep fx buf (opt_l (r_state (res_of s pos m0)) (vl (sst_code (s_q m0))))
                    (opt_l (r_version (res_of s pos m0)) (f_ver fx)) (r_st (res_of s pos m0))) r;
         data_at shb tbuf
           (offset_val (pos_after pos (res_of s pos m0)) buf, offset_val (Zlength s) buf) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
         memory_block shs (cap - Zlength s) (offset_val (Zlength s) buf);
         data_at shu (tarray tuint 8) usual_vals (gv _usual)).

Definition Gprog : funspecs := [].

(** The postcondition of the contract at given values of its WITH variables. *)
Definition rl_post (shr shb shs shu : share) (r b buf : val) (s : list byte) (cap pos : Z)
    (m0 : st) (fx : fixed) (gv : globals) : environ -> mpred :=
  ltac:(let sp := eval hnf in ngx_http_parse_request_line_spec in
        lazymatch sp with
        | (_, NDmk_funspec _ _ _ _ ?Post) =>
            let q := eval cbv beta iota in
              (Post (shr, shb, shs, shu, r, b, buf, s, cap, pos, m0, fx, gv)) in
            exact q
        end).

(** ** Parts of the function body, by position in the Clight AST *)

Inductive dir : Set := Lft | Rgt | Bdy.

Fixpoint sub (d : list dir) (s : statement) : statement :=
  match d, s with
  | [], _ => s
  | Lft :: d, Ssequence a _ => sub d a
  | Rgt :: d, Ssequence _ b => sub d b
  | Bdy :: d, Sloop a _ => sub d a
  | _, _ => Sskip
  end.

(** The cases of [switch (state)]. *)
Definition sw_cases : labeled_statements :=
  Eval cbv beta iota delta [sub fn_body f_ngx_http_parse_request_line] in
  match sub [Rgt; Lft; Rgt; Bdy; Rgt; Rgt] (fn_body f_ngx_http_parse_request_line) with
  | Sswitch _ ls => ls
  | _ => LSnil
  end.

Fixpoint ls_drop (n : nat) (ls : labeled_statements) : labeled_statements :=
  match n, ls with
  | O, _ => ls
  | S n', LScons _ _ r => ls_drop n' r
  | S _, LSnil => LSnil
  end.

Definition ls_head (ls : labeled_statements) : statement :=
  match ls with LScons _ s _ => s | LSnil => Sskip end.

(** The code of [case q:], up to the next [case]. *)
Definition s_case (i : nat) : statement := ls_head (ls_drop i sw_cases).

Definition cs_start := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 0.
Definition cs_method := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 1.
Definition cs_sp_uri := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 2.
Definition cs_schema := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 3.
Definition cs_schema_sl := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 4.
Definition cs_schema_slsl := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 5.
Definition cs_sp_host := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 6.
Definition cs_host_start := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 7.
Definition cs_host := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 8.
Definition cs_host_end := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 9.
Definition cs_ip_lit := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 10.
Definition cs_port_start := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 11.
Definition cs_port := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 12.
Definition cs_after_slash := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 13.
Definition cs_check_uri := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 14.
Definition cs_uri := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 15.
Definition cs_http_09 := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 16.
Definition cs_http_H := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 17.
Definition cs_http_HT := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 18.
Definition cs_http_HTT := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 19.
Definition cs_http_HTTP := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 20.
Definition cs_first_major := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 21.
Definition cs_major := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 22.
Definition cs_first_minor := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 23.
Definition cs_minor := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 24.
Definition cs_sp_after_digit := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 25.
Definition cs_almost := Eval cbv [s_case ls_head ls_drop sw_cases] in s_case 26.

(** ** Assertions *)

(** [*r] field by field.  A store into the 21-field struct through
    [data_at] takes VST about 10 s, through the [field_at] of one field a
    fraction of a second; so the lemmas about the states use this form, and
    the main proof converts once ([req_split]). *)
Definition req_at (shr : share) (fx : fixed) (buf : val) (stv verv : val) (m : st) (r : val)
    : list mpred :=
  [ field_at shr treq (DOT _method) (vl (s_method m)) r;
    field_at shr treq (DOT _http_version) verv r;
    field_at shr treq (DOT _http_protocol) (f_hplen fx, pval (s_hp m) (f_hp fx) buf) r;
    field_at shr treq (DOT _complex_uri) (fval (s_cx m) (f_cx fx)) r;
    field_at shr treq (DOT _quoted_uri) (fval (s_qu m) (f_qu fx)) r;
    field_at shr treq (DOT _plus_in_uri) (fval (s_pl m) (f_pl fx)) r;
    field_at shr treq (DOT _empty_path_in_uri) (fval (s_em m) (f_em fx)) r;
    field_at shr treq (DOT _state) stv r;
    field_at shr treq (DOT _uri_start) (pval (s_us m) (f_us fx) buf) r;
    field_at shr treq (DOT _uri_end) (pval (s_ue m) (f_ue fx) buf) r;
    field_at shr treq (DOT _uri_ext) (pval (s_ux m) (f_ux fx) buf) r;
    field_at shr treq (DOT _args_start) (pval (s_as m) (f_as fx) buf) r;
    field_at shr treq (DOT _request_start) (pval (s_rs m) (f_rs fx) buf) r;
    field_at shr treq (DOT _request_end) (pval (s_re m) (f_re fx) buf) r;
    field_at shr treq (DOT _method_end) (pval (s_me m) (f_me fx) buf) r;
    field_at shr treq (DOT _schema_start) (pval (s_ss m) (f_ss fx) buf) r;
    field_at shr treq (DOT _schema_end) (pval (s_se m) (f_se fx) buf) r;
    field_at shr treq (DOT _host_start) (pval (s_hs m) (f_hs fx) buf) r;
    field_at shr treq (DOT _host_end) (pval (s_he m) (f_he fx) buf) r;
    field_at shr treq (DOT _http_minor) (vs (s_minor m)) r;
    field_at shr treq (DOT _http_major) (vs (s_major m)) r;
    spacer shr 148 152 r ].

(** The buffer descriptor, the buffer and the table: unchanged by the loop. *)
Definition rest_at (shb shs shu : share) (b buf : val) (s : list byte) (cap pos : Z)
    (gv : globals) : list mpred :=
  [ dat shb tbuf (offset_val pos buf, offset_val (Zlength s) buf) b;
    dat shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
    memory_block shs (cap - Zlength s) (offset_val (Zlength s) buf);
    dat shu (tarray tuint 8) usual_vals (gv _usual) ].

(** Inside the body of the loop, at the byte [c] at offset [k], with the
    fields [m] and the local [state = stv]; [P] is a fact known there. *)
Definition PREGP (P : Prop) shr shb shs shu r b buf (s : list byte) (cap pos : Z) (m0 : st)
    (fx : fixed) (gv : globals) (k : Z) (m : st) (c stv : Z) : environ -> mpred :=
  PROPx [P]
  (LOCALx [temp _ch (vs c); temp _p (offset_val k buf); temp _state (vs stv);
           gvars gv; temp _r r; temp _b b]
  (SEPx (req_at shr fx buf (vl (sst_code (s_q m0))) (f_ver fx) m r
         ++ rest_at shb shs shu b buf s cap pos gv))).

Definition PREG shr shb shs shu r b buf (s : list byte) (cap pos : Z) (m0 : st)
    (fx : fixed) (gv : globals) (k : Z) (m : st) (c stv : Z) : environ -> mpred :=
  PROPx []
  (LOCALx [temp _ch (vs c); temp _p (offset_val k buf); temp _state (vs stv);
           gvars gv; temp _r r; temp _b b]
  (SEPx (req_at shr fx buf (vl (sst_code (s_q m0))) (f_ver fx) m r
         ++ rest_at shb shs shu b buf s cap pos gv))).

(** At a [break] out of [switch (state)]: this iteration's result [rr] is
    [RCont m'], and [state] and [*r] hold [m']. *)
Definition BRKA shr shb shs shu r b buf (s : list byte) (cap pos : Z) (m0 : st) (fx : fixed)
    (gv : globals) (k : Z) (rr : res) : environ -> mpred :=
  EX m' : st,
  PROPx [rr = RCont m']
  (LOCALx [temp _p (offset_val k buf); temp _state (vs (sst_code (s_q m')));
           gvars gv; temp _r r; temp _b b]
  (SEPx (req_at shr fx buf (vl (sst_code (s_q m0))) (f_ver fx) m' r
         ++ rest_at shb shs shu b buf s cap pos gv))).

(** In the code after [done:], after [b->pos = p + 1], with fields [m]. *)
Definition DONEA shr shb shs shu r b buf (s : list byte) (cap pos : Z) (m0 : st) (fx : fixed)
    (gv : globals) (k : Z) (m : st) : environ -> mpred :=
  PROPx []
  (LOCALx [temp _p (offset_val k buf); gvars gv; temp _r r; temp _b b]
  (SEPx (req_at shr fx buf (vl (sst_code (s_q m0))) (f_ver fx) m r
         ++ rest_at shb shs shu b buf s cap (k + 1) gv))).

(** The postcondition of the contract with [*r] field by field, and where
    a [return] goes. *)
Definition rl_post_f shr shb shs shu r b buf (s : list byte) (cap pos : Z) (m0 : st)
    (fx : fixed) (gv : globals) : environ -> mpred :=
  PROPx []
  (LOCALx [temp ret_temp (vl (r_rc (res_of s pos m0)))]
  (SEPx (req_at shr fx buf (opt_l (r_state (res_of s pos m0)) (vl (sst_code (s_q m0))))
                (opt_l (r_version (res_of s pos m0)) (f_ver fx)) (r_st (res_of s pos m0)) r
         ++ rest_at shb shs shu b buf s cap (pos_after pos (res_of s pos m0)) gv))).

Definition FNRET shr shb shs shu r b buf s cap pos m0 fx gv : ret_assert :=
  frame_ret_assert
    (function_body_ret_assert tlong (rl_post_f shr shb shs shu r b buf s cap pos m0 fx gv))
    (stackframe_of f_ngx_http_parse_request_line).

(** The postcondition of the code of one [case]: it falls through to the
    next case with [N], leaves the switch with [B], or returns. *)
Definition SWP (N B : environ -> mpred) (R : ret_assert) : ret_assert :=
  overridePost N (switch_ret_assert (overridePost B R)).

(** ** Pure lemmas *)

(** The result of the loop at the byte at [k]. *)
Definition lift (k : Z) (r : res) : out :=
  match r with
  | RCont m => OAgain (k + 1) m
  | RDone m => ODone k m
  | RErr rc m => OErr rc m
  end.

Lemma run_next bs pos k m0 m :
  0 <= pos <= k -> k < Zlength bs ->
  run bs pos (sublist pos k bs) m0 = OAgain k m ->
  run bs pos (sublist pos (k + 1) bs) m0 = lift k (step bs k m (Znth k bs)).
Proof.
  intros Hk Hn Hr. rewrite (sublist_split pos k (k + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite run_app, Hr. simpl.
  destruct (step bs k m (Znth k bs)); reflexivity.
Qed.

Lemma run_full bs pos m :
  0 <= pos <= Zlength bs ->
  run bs pos (skipn (Z.to_nat pos) bs) m = run bs pos (sublist pos (Zlength bs) bs) m.
Proof. intro. rewrite sublist_skip by lia. reflexivity. Qed.

(** A loop that stops at [k] stops there for the whole buffer. *)
Lemma run_stop bs pos k m0 o :
  0 <= pos <= k -> k < Zlength bs ->
  run bs pos (sublist pos (k + 1) bs) m0 = o ->
  (forall k' m, o <> OAgain k' m) ->
  run bs pos (skipn (Z.to_nat pos) bs) m0 = o.
Proof.
  intros Hk Hn Hr Ho. rewrite run_full by lia.
  rewrite (sublist_split pos (k + 1) (Zlength bs)) by lia.
  rewrite run_app, Hr. destruct o as [k' m| |]; auto.
  exfalso. eapply Ho. reflexivity.
Qed.

Lemma M64_eq : M64 = Int64.modulus.
Proof. reflexivity. Qed.

Lemma add64_repr a b : Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

(** [p - j] and [p + j] for a pointer into the buffer. *)
Lemma sub_pi_buf p k j :
  isptr p -> 0 <= j <= Int.max_signed ->
  force_val (sem_sub_pi tuchar Signed (offset_val k p) (Vint (Int.repr j))) = offset_val (k - j) p.
Proof.
  intros Hp Hj. destruct p; try contradiction. unfold sem_sub_pi. simpl. f_equal.
  unfold Ptrofs.of_ints. rewrite Int.signed_repr by rep_lia.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  rewrite Ptrofs.sub_add_opp, Ptrofs.add_assoc. f_equal.
  rewrite <- Ptrofs.sub_add_opp.
  unfold Ptrofs.sub. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_sub; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma add_pi_buf p k j :
  isptr p -> 0 <= j <= Int.max_signed ->
  force_val (sem_add_ptr_int tuchar Signed (offset_val k p) (Vint (Int.repr j))) = offset_val (k + j) p.
Proof.
  intros Hp Hj. destruct p; try contradiction. unfold sem_add_ptr_int. simpl. f_equal.
  unfold Ptrofs.of_ints. rewrite Int.signed_repr by rep_lia.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  rewrite Ptrofs.add_assoc. f_equal.
  unfold Ptrofs.add. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma ze16 c : 0 <= c <= 65535 -> Int.zero_ext 16 (Int.repr c) = Int.repr c.
Proof.
  intro. apply Int.same_bits_eq. intros k Hk.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt k 16); auto.
  rewrite Int.testbit_repr by auto.
  symmetry. apply (Z.bits_above_log2 c k); [lia|].
  destruct (Z.eq_dec c 0); [subst; simpl; lia|].
  assert (Z.log2 c < 16) by (apply Z.log2_lt_pow2; simpl; lia). lia.
Qed.

(** A store into a 16-bit field keeps the low 16 bits. *)
Lemma ze16_mod x : 0 <= x <= Int.max_unsigned -> Int.zero_ext 16 (Int.repr x) = Int.repr (x mod 65536).
Proof.
  intro H. apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_zero_ext by lia. rewrite !Int.testbit_repr by auto.
  change 65536 with (2 ^ 16). destruct (zlt i 16).
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** ** Character tests on C values *)

(** [c = (u_char) (ch | 0x20); c >= 'a' && c <= 'z'] is [is_alpha]. *)
Lemma lor20_alpha c :
  0 <= c <= 255 ->
  ((97 <=? Z.lor c 32) && (Z.lor c 32 <=? 122))%bool = is_alpha c /\ 0 <= Z.lor c 32 <= 255.
Proof.
  intro H.
  assert (E : forallb (fun c => (Bool.eqb ((97 <=? Z.lor c 32) && (Z.lor c 32 <=? 122)) (is_alpha c)
                                 && (0 <=? Z.lor c 32) && (Z.lor c 32 <=? 255))%bool)
                      (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in E.
  specialize (E c). spec E.
  { replace c with (Z.of_nat (Z.to_nat c)) by lia. apply in_map, in_seq. lia. }
  apply andb_true_iff in E. destruct E as [E E3]. apply andb_true_iff in E. destruct E as [E1 E2].
  apply Bool.eqb_prop in E1. apply Z.leb_le in E2, E3. auto.
Qed.

Lemma or_repr a b : 0 <= a <= 255 -> 0 <= b <= 255 -> Int.or (Int.repr a) (Int.repr b) = Int.repr (Z.lor a b).
Proof.
  intros. apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_or by auto. rewrite !Int.testbit_repr by auto. rewrite Z.lor_spec. reflexivity.
Qed.

(** [usual[ch >> 5] & (1U << (ch & 0x1f))] is [is_usual]; the two forms are
    what VST leaves in the branches of the [if]. *)
Definition usual_z (c : Z) : Z :=
  Z.land (Int.unsigned (Int.repr (Znth (Z.shiftr c 5) usual_tbl)))
         (Int.unsigned (Int.shl (Int.repr 1) (Int.and (Int.repr c) (Int.repr 31)))).
Definition usual_i (c : Z) : int :=
  Int.and (Int.repr (Znth (Z.shiftr c 5) usual_tbl))
          (Int.shl (Int.repr 1) (Int.and (Int.repr c) (Int.repr 31))).

Lemma byte_cases (P : Z -> bool) :
  forallb P (map Z.of_nat (seq 0 256)) = true -> forall c, 0 <= c <= 255 -> P c = true.
Proof.
  intros E c H. rewrite forallb_forall in E. apply E.
  replace c with (Z.of_nat (Z.to_nat c)) by lia. apply in_map, in_seq. lia.
Qed.

Lemma usual_true c : 0 <= c <= 255 -> usual_z c <> 0 -> is_usual c = true.
Proof.
  intros H N.
  pose proof (byte_cases (fun c => Bool.eqb (negb (usual_z c =? 0)) (is_usual c))
                ltac:(vm_compute; reflexivity) c H) as E.
  apply Bool.eqb_prop in E. rewrite <- E. apply negb_true_iff, Z.eqb_neq, N.
Qed.

Lemma usual_false c : 0 <= c <= 255 -> usual_i c = Int.zero -> is_usual c = false.
Proof.
  intros H N.
  pose proof (byte_cases (fun c => Bool.eqb (negb (Int.eq (usual_i c) Int.zero)) (is_usual c))
                ltac:(vm_compute; reflexivity) c H) as E.
  apply Bool.eqb_prop in E. rewrite <- E, N. reflexivity.
Qed.

Lemma land31_lt c :
  0 <= c <= 255 -> Int.unsigned (Int.repr (Z.land c 31)) < Int.unsigned Int.iwordsize.
Proof.
  intro H.
  pose proof (byte_cases (fun c => Int.unsigned (Int.repr (Z.land c 31)) <? Int.unsigned Int.iwordsize)
                ltac:(vm_compute; reflexivity) c H) as E.
  apply Z.ltb_lt in E. exact E.
Qed.

Lemma shr5 c : 0 <= c <= 255 -> Int.shr (Int.repr c) (Int.repr 5) = Int.repr (Z.shiftr c 5).
Proof.
  intro. unfold Int.shr. rewrite Int.signed_repr by rep_lia.
  rewrite Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma shr5_range c : 0 <= c <= 255 -> 0 <= Z.shiftr c 5 < 8.
Proof.
  intro. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 5) with 32.
  split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

Lemma Znth_usual_vals i : 0 <= i < 8 -> Znth i usual_vals = Vint (Int.repr (Znth i usual_tbl)).
Proof. intro. unfold usual_vals. rewrite Znth_map by (change (Zlength usual_tbl) with 8; lia). reflexivity. Qed.

(** ** Pointer comparisons within the buffer (as in Verif_status_line.v) *)

Lemma buf_wvp sh n l buf k :
  readable_share sh -> 0 < n -> 0 <= k <= n ->
  dat sh (tarray tuchar n) l buf |-- weak_valid_pointer (offset_val k buf).
Proof.
  intros. eapply derives_trans; [apply data_at_memory_block|].
  replace (sizeof (tarray tuchar n)) with n by (simpl; lia).
  apply memory_block_weak_valid_pointer; try lia. apply readable_nonidentity; auto.
Qed.

(** The same when the input may be empty but the buffer has room. *)
Lemma buf_wvp2 sh n cap l buf k :
  readable_share sh -> 0 <= n <= cap -> 0 < cap -> 0 <= k <= n ->
  dat sh (tarray tuchar n) l buf * memory_block sh (cap - n) (offset_val n buf)
  |-- weak_valid_pointer (offset_val k buf).
Proof.
  intros Hsh Hn Hcap Hk. destruct (Z.eq_dec n 0) as [E|E].
  - subst n. assert (k = 0) by lia. subst k.
    apply sepcon_weak_valid_pointer2.
    eapply derives_trans;
      [apply (memory_block_weak_valid_pointer sh (cap - 0) (offset_val 0 buf) 0);
       [lia | lia | apply readable_nonidentity; auto] |].
    rewrite offset_offset_val. apply derives_refl.
  - apply sepcon_weak_valid_pointer1. apply buf_wvp; auto; lia.
Qed.

Lemma test_order_offsets P buf k1 k2 :
  isptr buf ->
  P |-- weak_valid_pointer (offset_val k1 buf) ->
  P |-- weak_valid_pointer (offset_val k2 buf) ->
  P |-- denote_tc_test_order (offset_val k1 buf) (offset_val k2 buf).
Proof.
  intros Hp H1 H2. destruct buf; try contradiction.
  unfold denote_tc_test_order, test_order_ptrs. simpl.
  unfold sameblock. simpl. destruct (peq b b) as [E|C]; [|congruence]. simpl.
  apply andp_right; auto.
Qed.

Lemma cmp_lt_buf n buf k1 k2 :
  field_compatible (tarray tuchar n) [] buf -> 0 <= k1 <= n -> 0 <= k2 <= n ->
  sem_cmp_pp Clt (offset_val k1 buf) (offset_val k2 buf) = Some (bool2val (k1 <? k2)).
Proof.
  intros (Hp & _ & Hsz & _) ? ?. destruct buf; try contradiction.
  simpl in Hsz. pose proof (Ptrofs.unsigned_range i).
  unfold sem_cmp_pp. simpl. rewrite dec_eq_true. simpl.
  unfold Ptrofs.ltu. rewrite Z.mul_1_l, Z.max_r in Hsz by lia.
  rewrite !Ptrofs.add_unsigned.
  rewrite (Ptrofs.unsigned_repr k1), (Ptrofs.unsigned_repr k2) by rep_lia.
  rewrite !Ptrofs.unsigned_repr by rep_lia.
  destruct (zlt _ _), (Z.ltb_spec k1 k2); try lia; reflexivity.
Qed.

(** [r->request_end == NULL] is defined when the field points into the
    buffer (or one past its end). *)
Transparent denote_tc_test_eq.
Lemma test_eq_null P buf e :
  isptr buf ->
  P |-- weak_valid_pointer (offset_val e buf) ->
  P |-- denote_tc_test_eq (offset_val e buf) nullval.
Proof.
  intros Hp H. destruct buf; try contradiction.
  unfold denote_tc_test_eq, nullval. simpl.
  apply andp_right; [apply prop_right; reflexivity | exact H].
Qed.
Opaque denote_tc_test_eq.

(** [p - m] for two pointers into the buffer. *)
Lemma sub_buf n buf k h :
  field_compatible (tarray tuchar n) [] buf -> 0 <= h <= k -> k <= n ->
  sem_sub_pp tuchar (offset_val k buf) (offset_val h buf) = Some (Vlong (Int64.repr (k - h))).
Proof.
  intros (Hp & _ & Hsz & _) ? ?. destruct buf; try contradiction.
  simpl in Hsz. rewrite Z.mul_1_l, Z.max_r in Hsz by lia. pose proof (Ptrofs.unsigned_range i).
  unfold sem_sub_pp. simpl. rewrite dec_eq_true. simpl.
  f_equal. unfold Vptrofs. simpl. f_equal.
  change (Ptrofs.repr 1) with Ptrofs.one.
  rewrite Ptrofs.divs_one by (unfold Ptrofs.zwordsize, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize; simpl; lia).
  unfold Ptrofs.sub. rewrite !Ptrofs.add_unsigned.
  rewrite (Ptrofs.unsigned_repr k), (Ptrofs.unsigned_repr h) by rep_lia.
  rewrite !Ptrofs.unsigned_repr by rep_lia.
  unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. f_equal. lia.
Qed.

Lemma eval_sub_buf n buf k h :
  field_compatible (tarray tuchar n) [] buf -> 0 <= h <= k -> k <= n ->
  eval_binop Osub (tptr tuchar) (tptr tuchar) (offset_val k buf) (offset_val h buf) =
  Vlong (Int64.repr (k - h)).
Proof. intros. unfold eval_binop. simpl. rewrite (sub_buf n) by auto. reflexivity. Qed.

Lemma samebase_buf P buf k h :
  isptr buf ->
  P |-- denote_tc_samebase (offset_val k buf) (offset_val h buf) &&
        !! isptr (offset_val k buf) && !! isptr (offset_val h buf).
Proof.
  intro Hp. destruct buf; try contradiction. unfold denote_tc_samebase. simpl.
  repeat apply andp_right; apply prop_right; auto.
  destruct (peq b b); [reflexivity | congruence].
Qed.

(** ** Tactics *)

Ltac rl_simpl :=
  try unfold req_at, rest_at in *;
  cbn [s_q s_method s_major s_minor s_rs s_me s_ss s_se s_hs s_he s_us s_ue s_ux s_as s_re s_hp
       s_cx s_qu s_pl s_em
       set_q set_method set_major set_minor set_rs set_me set_ss set_se set_hs set_he set_us
       set_ue set_ux set_as set_re set_hp set_cx set_qu set_pl set_em sst_code hostish
       req_rep req_at rest_at app pval fval padd] in *.

(** Turn comparison facts in hypotheses into [Z] facts. *)
Ltac zhyps :=
  repeat match goal with
  | H : context [Int64.unsigned (Int64.repr ?x)] |- _ => rewrite (Int64.unsigned_repr x) in H by rep_lia
  | H : context [Int.unsigned (Int.repr ?x)] |- _ => rewrite (Int.unsigned_repr x) in H by rep_lia
  | H : context [Int.signed (Int.repr ?x)] |- _ => rewrite (Int.signed_repr x) in H by rep_lia
  | H : context [Int.zero_ext 8 (Int.repr ?x)] |- _ => rewrite (ze8 x) in H by rep_lia
  | H : Int.repr ?a = Int.repr ?b |- _ =>
      apply repr_inj_unsigned in H; [|rep_lia|rep_lia]
  | H : Int64.eq (Int64.repr ?a) (Int64.repr ?b) = true |- _ => apply Int64.same_if_eq in H
  | H : Int64.repr ?a = Int64.repr ?b |- _ =>
      apply repr_inj_unsigned64 in H; [|rep_lia|rep_lia]
  | H : Int64.repr ?a <> Int64.repr ?b |- _ =>
      let E := fresh in
      assert (E : a <> b) by (let X := fresh in intro X; apply H; rewrite X; reflexivity);
      clear H
  | H : Int.repr ?a <> Int.repr ?b |- _ =>
      let E := fresh in assert (E : a <> b) by (intro; subst; apply H; reflexivity); clear H
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H; destruct H
  | H : (_ || _)%bool = true |- _ => apply orb_true_iff in H; destruct H
  | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ >? _) = true |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_lt in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_ge in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end.

(** [t] is a numeral. *)
Ltac is_pnum p :=
  lazymatch p with xH => idtac | xO ?q => is_pnum q | xI ?q => is_pnum q end.
Ltac is_znum t :=
  lazymatch t with Z0 => idtac | Zpos ?p => is_pnum p | Zneg ?p => is_pnum p end.
(** [b] is built from comparisons of numerals.  ([compute] on anything
    else, such as [Int64.eq (Int64.repr x) _], does not return.) *)
Ltac is_cbool b :=
  lazymatch b with
  | true => idtac
  | false => idtac
  | Z.eqb ?x ?y => is_znum x; is_znum y
  | Z.leb ?x ?y => is_znum x; is_znum y
  | Z.ltb ?x ?y => is_znum x; is_znum y
  | andb ?x ?y => is_cbool x; is_cbool y
  | orb ?x ?y => is_cbool x; is_cbool y
  | negb ?x => is_cbool x
  end.

(** Evaluate the comparisons between constants in the goal. *)
Ltac ceval :=
  repeat match goal with
  | |- context [Z.eqb ?a ?b] =>
      is_znum a; is_znum b;
      let v := eval compute in (Z.eqb a b) in change (Z.eqb a b) with v
  | |- context [Z.leb ?a ?b] =>
      is_znum a; is_znum b;
      let v := eval compute in (Z.leb a b) in change (Z.leb a b) with v
  | |- context [Z.ltb ?a ?b] =>
      is_znum a; is_znum b;
      let v := eval compute in (Z.ltb a b) in change (Z.ltb a b) with v
  end; cbn [andb orb negb].

(** Drop hypotheses [b = true] / [b = false] with [b] a constant. *)
Ltac clear_closed :=
  repeat match goal with
  | H : ?b = _ |- _ => is_cbool b; clear H
  end.

(** Use the hypotheses [a <> b] and [a = b] for the tests [a =? b] of the
    goal, then drop the [a <> b]: [lia] splits on each of them, and the
    default branch of a [switch] has one per case. *)
Ltac use_ne :=
  repeat match goal with
  | H : ?a <> ?b |- context [Z.eqb ?a ?b] => rewrite (proj2 (Z.eqb_neq a b) H)
  | H : ?a = ?b |- context [Z.eqb ?a ?b] => rewrite (proj2 (Z.eqb_eq a b) H)
  end; cbn [andb orb negb].
Ltac drop_ne :=
  repeat match goal with
  | H : ?a <> ?b |- _ => lazymatch type of a with Z => clear H | int => clear H end
  end.

(** Decide the comparisons of [step] in the goal. *)
Ltac sdec :=
  repeat (match goal with
  | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | |- context [Z.gtb ?a ?b] => rewrite (Z.gtb_ltb a b)
  | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  end; cbn [andb orb negb]; try lia); try reflexivity.

(** Leftover equalities between C values and model values. *)
Ltac fix_vals :=
  unfold vl, vs in *;
  rewrite ?sub_repr;
  rewrite ?sub_pi_buf by (auto; rep_lia);
  rewrite ?add_pi_buf by (auto; rep_lia);
  repeat match goal with
  | |- context [Int.unsigned (Int.repr ?x)] => rewrite (Int.unsigned_repr x) by rep_lia
  end;
  repeat match goal with
  | |- context [Int.signed (Int.repr ?x)] => rewrite (Int.signed_repr x) by rep_lia
  end;
  rewrite ?add64_repr;
  repeat match goal with
  | |- context [Int.zero_ext 16 (Int.repr ?x)] => rewrite (ze16 x) by rep_lia
  end;
  try reflexivity;
  try (f_equal; f_equal; lia);
  try (apply derives_refl'; repeat f_equal; lia).

(** [forward_if] on [if (..) t = ..; else t = ..;]: the post is the current
    precondition plus [temp x v]. *)
Ltac fif x v :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx (temp x v :: Q) (SEPx R)))
  end.

(** A hypothesis [a <> b] with [a] and [b] equal by computation. *)
Ltac kill_ne :=
  try solve [exfalso; match goal with H : ?a <> ?b |- _ => apply H; reflexivity end];
  try solve [match goal with H : context [if ?b then Int.one else _] |- _ =>
    let Eb := fresh "Eb" in
    destruct b eqn:Eb; simpl in Eb; zhyps; try lia; try discriminate;
    try (exfalso; apply H; reflexivity);
    try (exfalso; apply Int.one_not_zero; exact H) end].

Lemma int_eq_repr a b :
  0 <= a <= Int.max_unsigned -> 0 <= b <= Int.max_unsigned ->
  Int.eq (Int.repr a) (Int.repr b) = (a =? b).
Proof.
  intros. unfold Int.eq. rewrite !Int.unsigned_repr by lia.
  destruct (zeq a b), (Z.eqb_spec a b); try lia; reflexivity.
Qed.

Lemma int_lt_repr a b :
  Int.min_signed <= a <= Int.max_signed -> Int.min_signed <= b <= Int.max_signed ->
  Int.lt (Int.repr a) (Int.repr b) = (a <? b).
Proof.
  intros. unfold Int.lt. rewrite !Int.signed_repr by lia.
  destruct (zlt a b), (Z.ltb_spec a b); try lia; reflexivity.
Qed.

Ltac fifb_fin :=
  unfold bool2val; rewrite ?ze8 by rep_lia; rewrite ?int_eq_repr by rep_lia;
  rewrite ?int_lt_repr by rep_lia;
  zhyps; zdec; kill_ne.

(** [if (..) t = 1; else t = (tbool) ..;] with [t] = [bexp]. *)
Ltac fifb x bexp :=
  fif x (Vint (if bexp then Int.one else Int.zero));
  [ forward; entailer!!; fifb_fin
  | forward; entailer!!; fifb_fin
  | idtac ].

(** After [if (t)] on [t = (if b then 1 else 0)]: learn [b]. *)
Ltac bool_branch :=
  match goal with
  | H : context [if ?b then Int.one else _] |- _ =>
      let E := fresh "Eb" in
      destruct b eqn:E; try discriminate; try contradiction;
      try (exfalso; apply H; reflexivity); clear H
  end.

(** Discharge the switch cases that cannot be taken. *)
Ltac kill_cases :=
  try (exfalso; lia);
  try match goal with NE : ?x <> ?x |- _ => contradiction (NE eq_refl) end.

(** Load a 16-bit field. *)
Ltac load16 :=
  forward; try solve [entailer!!; unfold vs; simpl; rewrite ?Int.unsigned_repr by rep_lia; rep_lia].

(** [res_of s pos m0 = finish o] for every way [o] the loop stops at this
    byte with result [rr]. *)
Definition STOP (s : list byte) (pos : Z) (m0 : st) (k : Z) (rr : res) : Prop :=
  forall o, lift k rr = o -> (forall k' m', o <> OAgain k' m') -> res_of s pos m0 = finish o.

Lemma mt_range x : 0 <= x < M64 -> 0 <= x <= Int64.max_unsigned.
Proof. unfold M64. rep_lia. Qed.

(** The range facts of [safe], as hypotheses. *)
Ltac use_safe H :=
  let Hmj := fresh "Hmj" in let Hmn := fresh "Hmn" in let Hmt := fresh "Hmt" in
  let Hrs := fresh "Hrs" in let Hse := fresh "Hse" in let Hal := fresh "Hal" in
  let Hre := fresh "Hre" in
  pose proof H as (Hmj & Hmn & Hmt & Hrs & Hse & Hal & Hre);
  (* not as a literal: [forward_if] does not return with [2^64] among the hypotheses *)
  apply mt_range in Hmt.

(** Use the known state [s_q m = q]. *)
Ltac rw_q := repeat match goal with Hq : s_q ?m = _ |- context [s_q ?m] => rewrite Hq end.

(** Use a known pointer field ([s_se m = PAt e], ...). *)
Ltac rw_p :=
  repeat match goal with
  | H : s_se ?m = PAt _ |- context [s_se ?m] => rewrite H
  | H : s_rs ?m = PAt _ |- context [s_rs ?m] => rewrite H
  | H : s_re ?m = _ |- context [s_re ?m] => rewrite H
  end.

(** Prove [rr = R], where [rr] is this iteration's result in the model,
    from the facts collected along the C branch. *)
Ltac solve_step :=
  unfold step, port_start, port, uri_end, host_start, host, host_end, after_host;
  rw_q;
  repeat match goal with Hu : is_usual _ = _ |- _ => rewrite Hu end;
  unfold is_mchar, is_alpha in *; unfold is_upper, is_digit, is_ctl in *;
  unfold M_CONNECT, M_GET in *; rl_simpl; rw_p; rl_simpl;
  clear_closed; ceval; zhyps; use_ne; drop_ne; sdec; try congruence.

Ltac res_simpl :=
  unfold pos_after; cbn [finish lift r_rc r_pos r_state r_st r_version opt_l]; rl_simpl.

(** [break] out of [switch (state)]: the loop continues with fields [m']. *)
Ltac cont_gen brk m' :=
  lazymatch goal with Hstop : STOP _ _ _ ?k ?rr |- _ =>
    let Hs := fresh "Hs" in
    assert (Hs : rr = RCont m') by solve_step;
    clear_closed; drop_ne;
    (match brk with true => repeat forward | false => idtac end);
    unfold BRKA; Exists m'; rl_simpl; rw_q; rw_p; rl_simpl;
    rewrite ?sub_pi_buf, ?add_pi_buf by (auto; rep_lia);
    entailer!!; fix_vals
  end.
Ltac cont m' := cont_gen true m'.
(** Establish [BRKA] without leaving the switch (an inner switch joins first). *)
Ltac cont0 m' := cont_gen false m'.

(** [return ..] from inside the loop: the step result is [R]. *)
Ltac stop_with R tac :=
  lazymatch goal with Hstop : STOP _ _ _ ?k ?rr |- _ =>
    let Hs := fresh "Hs" in let Hp := fresh "Hp" in
    assert (Hs : rr = R) by solve_step;
    clear_closed; drop_ne;
    pose proof (Hstop (lift k R)) as Hp;
    rewrite Hs in Hp; specialize (Hp eq_refl);
    let Hq := fresh "Hq" in
    assert (Hq : forall k' m', lift k R <> OAgain k' m')
      by (simpl; let E := fresh in intros ? ? E; discriminate E);
    specialize (Hp Hq); clear Hq;
    tac;
    rewrite Hp; res_simpl; rw_p; rl_simpl;
    rewrite ?sub_pi_buf, ?add_pi_buf by (auto; rep_lia);
    entailer!!; fix_vals
  end.
Ltac stop R := stop_with R ltac:(repeat forward).

(** After an inner [switch (ch)], the [break] out of the outer one. *)
Ltac after_inner :=
  unfold BRKA; let m' := fresh "m'" in
  Intros m'; forward; Exists m'; entailer!!.

(** [t = usual[ch >> 5]; if (t & (1U << (ch & 0x1f)))]: two goals, with
    [is_usual c = true] and [is_usual c = false]. *)
Ltac usual_if c Hc :=
  forward;
  [ entailer!!; rewrite shr5 by lia; pose proof (shr5_range c Hc);
    rewrite Int.signed_repr by rep_lia; lia
  | entailer!!; rewrite shr5 by lia; pose proof (shr5_range c Hc);
    rewrite Int.signed_repr by rep_lia; rewrite Znth_usual_vals by lia; exact I
  | rewrite shr5 by lia;
    rewrite (Int.signed_repr (Z.shiftr c 5)) by (pose proof (shr5_range c Hc); rep_lia);
    rewrite Znth_usual_vals by (apply shr5_range; lia);
    forward_if;
    [ entailer!!; apply land31_lt; lia
    | match goal with H : context [Int.shl] |- _ =>
        let Hu := fresh "Hu" in pose proof (usual_true c Hc H) as Hu; clear H end
    | match goal with H : context [Int.shl] |- _ =>
        let Hu := fresh "Hu" in pose proof (usual_false c Hc H) as Hu; clear H end ] ].

(** The temporary of the [if (..) t = ..; else t = ..;] at the head of the
    statement (clightgen's form of [&&] and [||]). *)
Ltac head_if_temp k :=
  repeat (apply -> seq_assoc);
  lazymatch goal with
  | |- semax _ _ (Ssequence (Sifthenelse _ (Sset ?t _) (Sset ?t _)) _) _ => k t
  | |- semax _ _ (Sifthenelse _ (Sset ?t _) (Sset ?t _)) _ => k t
  end.

(** The next [&&] / [||] step, with value [bexp]. *)
Ltac fb bexp := head_if_temp ltac:(fun t => fifb t bexp).

(** [c = (u_char) (ch | 0x20);] *)
Ltac fwd_lor c Hc :=
  let Hlor := fresh "Hlor" in
  pose proof (proj2 (lor20_alpha c Hc)) as Hlor;
  forward;
  rewrite (or_repr c 32) by lia;
  rewrite !(ze8 (Z.lor c 32)) by lia.

(** After [if (c >= 'a' && c <= 'z')]: learn [is_alpha]. *)
Ltac alpha_branch c Hc :=
  bool_branch;
  match goal with E : ((97 <=? Z.lor c 32) && (Z.lor c 32 <=? 122))%bool = _ |- _ =>
    rewrite (proj1 (lor20_alpha c Hc)) in E end.

(** Normalise a value just stored into a 16-bit field. *)
Ltac norm16 :=
  rewrite ?sub_repr, ?mul_repr, ?add_repr;
  repeat match goal with
  | |- context [Int.zero_ext 16 (Int.repr ?x)] =>
      first [ rewrite (ze16 x) by rep_lia | rewrite (ze16_mod x) by rep_lia ]
  end.

Lemma int64_eq_repr a b :
  0 <= a <= Int64.max_unsigned -> 0 <= b <= Int64.max_unsigned ->
  Int64.eq (Int64.repr a) (Int64.repr b) = (a =? b).
Proof.
  intros. unfold Int64.eq. rewrite !Int64.unsigned_repr by lia.
  destruct (zeq a b), (Z.eqb_spec a b); try lia; reflexivity.
Qed.

(** [r->http_major * 1000 + r->http_minor], converted to [ngx_uint_t]. *)
Lemma ver_val mj mn :
  0 <= mj <= 65535 -> 0 <= mn <= 65535 ->
  Int64.repr (Int.signed (Int.add (Int.mul (Int.repr mj) (Int.repr 1000)) (Int.repr mn)))
  = Int64.repr (mj * 1000 + mn).
Proof. intros. rewrite mul_repr, add_repr, Int.signed_repr by rep_lia. reflexivity. Qed.

(** ** The code after [done:] *)

Ltac st_eval t :=
  eval cbn [s_q s_method s_major s_minor s_rs s_me s_ss s_se s_hs s_he s_us s_ue s_ux s_as s_re
            s_hp s_cx s_qu s_pl s_em
            set_q set_method set_major set_minor set_rs set_me set_ss set_se set_hs set_he set_us
            set_ue set_ux set_as set_re set_hp set_cx set_qu set_pl set_em] in t.

(** [t = (r->http_version == 9 && r->method != NGX_HTTP_GET)] as a value. *)
Ltac ver_fin :=
  unfold Int64.cmpu, M_GET; rewrite ?int64_eq_repr by rep_lia; zhyps; use_ne;
  repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b) end;
  reflexivity.

(** The entailment of the contract's postcondition at a [return]. *)
Ltac ret_post Hp :=
  rewrite Hp; res_simpl; rw_p; rl_simpl; rw_p; rl_simpl;
  repeat match goal with Eb : _ = true |- _ => rewrite Eb | Eb : _ = false |- _ => rewrite Eb end;
  entailer!!; fix_vals.

(** From [r->http_version = ...] to the two [return]s; [md] is the model
    state at [goto done], [Hp] says that the call's result is
    [finish (ODone k md)]. *)
Ltac done_tail md Hp :=
  let mj := st_eval (s_major md) in
  let mn := st_eval (s_minor md) in
  let mt := st_eval (s_method md) in
  load16; load16;
  forward; rewrite (ver_val mj mn) by lia;
  forward; change (Int.signed (Int.repr 0)) with 0;
  forward;
  repeat (apply -> seq_assoc);
  lazymatch goal with
  | |- semax _ _ (Ssequence (Sifthenelse _ (Ssequence (Sset _ _) (Sset ?t _)) (Sset ?t _)) _) _ =>
      fif t (Vint (if ((mj * 1000 + mn =? 9) && negb (mt =? M_GET))%bool
                   then Int.one else Int.zero))
  end;
  [ forward; forward; entailer!!; ver_fin
  | forward; entailer!!; ver_fin
  | forward_if;
    [ bool_branch; forward; ret_post Hp
    | bool_branch; forward; ret_post Hp ] ].

Ltac to_done DA :=
  unfold DONEA; rl_simpl; rw_p; rl_simpl.

(** [if (r->request_end == NULL) r->request_end = p;] and the rest, when
    the field is NULL, and when it is [buf + e]. *)
Ltac done_null DA k md Hp :=
  forward;
  forward_if (DA k (set_re md (PAt k)));
  [ forward; to_done DA; entailer!!
  | exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end
  | to_done DA; done_tail md Hp ].

Lemma offset_not_null p e : isptr p -> offset_val e p <> nullval.
Proof. intros H E. destruct p; try contradiction. discriminate E. Qed.

(** [.. * buffer * rest of the buffer * table |-- weak_valid_pointer (buf + e)] *)
Ltac wvp_buf :=
  apply sepcon_weak_valid_pointer1; rewrite sepcon_assoc;
  apply sepcon_weak_valid_pointer2; apply buf_wvp2; [auto | lia | lia | lia].

Ltac done_ptr DA k md Hp :=
  forward;
  forward_if (DA k md);
  [ apply test_eq_null; [auto | wvp_buf]
  | exfalso; match goal with H : offset_val ?e ?p = nullval |- _ =>
      apply (offset_not_null p e) in H; [contradiction | auto] end
  | forward; to_done DA; entailer!!
  | to_done DA; done_tail md Hp ].

(** [goto done] with model state [md]; [DA] is [DONEA] at the section's
    variables. *)
Ltac jump_done DA md :=
  lazymatch goal with Hstop : STOP _ _ _ ?k ?rr |- _ =>
    let Hs := fresh "Hs" in let Hp := fresh "Hp" in
    assert (Hs : rr = RDone md) by solve_step;
    clear_closed; drop_ne;
    pose proof (Hstop (lift k (RDone md))) as Hp;
    rewrite Hs in Hp; specialize (Hp eq_refl);
    let Hq := fresh "Hq" in
    assert (Hq : forall k' m', lift k (RDone md) <> OAgain k' m')
      by (simpl; let E := fresh in intros ? ? E; discriminate E);
    specialize (Hp Hq); clear Hq;
    forward;
    rewrite ?add_pi_buf by (auto; rep_lia);
    lazymatch goal with
    | |- context [field_at _ _ (DOT _request_end) (pval (s_re ?m) _ _) _] =>
        lazymatch goal with
        | Hre : match s_re m with PKeep => False | PNull => True | PAt _ => _ end |- _ =>
            let e := fresh "e" in let Ere := fresh "Ere" in
            destruct (s_re m) as [| |e] eqn:Ere; [exfalso; exact Hre | | ]; cbn [pval];
            [ done_null DA k md Hp | done_ptr DA k md Hp ]
        end
    | |- context [field_at _ _ (DOT _request_end) (offset_val _ _) _] => done_ptr DA k md Hp
    end
  end.
