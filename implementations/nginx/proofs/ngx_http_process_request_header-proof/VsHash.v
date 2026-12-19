(** * Wildcard hashes: layout, model and contracts of ngx_hash_find_wc_head,
    ngx_hash_find_wc_tail and ngx_hash_find_combined (nginx-1.31.10)

    The C is [c/ngx_http_vserver.c] (the originals over an LP64 shim; the
    low-bit tests and masks of a value call [ngx_hash_vtag] and
    [ngx_hash_vuntag], specified here).  The exact hash a node holds is read
    with [ngx_hash_find], whose ideal ([nginx/ngx_hash_find-ideal]) is
    restated over this unit's layout with the definitions of its proof
    ([Verif_hash_find]: [table_ok], [find_val], [base_aligned8]). *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib.
From NginxFV Require Verif_hash_find.
From NginxFV Require Import ngx_http_vserver.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation telt := (Tstruct _ngx_hash_elt_s noattr).
Notation thash := (Tstruct _ngx_hash_s noattr).
Notation thwc := (Tstruct _ngx_hash_wildcard_s noattr).
Notation tcomb := (Tstruct _ngx_hash_combined_s noattr).

Notation vl z := (Vlong (Int64.repr z)) (only parsing).

(** [data_at] / [field_at] at this unit's [compspecs] (for assertions under
    [EX], where the instance is not inferred before [reptype] is needed). *)
Notation dat := (@data_at CompSpecs).
Notation fat := (@field_at CompSpecs).


Notation cbucket := (option (block * Z * list Verif_hash_find.entry)).
Notation base_aligned8 := Verif_hash_find.base_aligned8.
Notation table_ok := Verif_hash_find.table_ok.
Notation bucket_val := Verif_hash_find.bucket_val.
Notation find_val := Verif_hash_find.find_val.
Notation to_table := Verif_hash_find.to_table.

(** ** The table of one hash, as in [Verif_hash_find] (same text, this
    unit's [compspecs]) *)

Definition head_rep (sh : share) (b : block) (o : Z) (e : Verif_hash_find.entry) : mpred :=
  (field_at sh telt (DOT _value) (snd e) (Vptr b (Ptrofs.repr o)) *
   field_at sh telt (DOT _len) (Vint (Int.repr (Zlength (fst e)))) (Vptr b (Ptrofs.repr o)) *
   data_at sh (tarray tuchar (Zlength (fst e))) (map Vubyte (fst e)) (Vptr b (Ptrofs.repr (o + 10))) *
   valid_pointer (snd e))%logic.

Fixpoint bucket_rep (sh : share) (b : block) (o : Z) (es : list Verif_hash_find.entry) : mpred :=
  match es with
  | [] => field_at sh telt (DOT _value) nullval (Vptr b (Ptrofs.repr o))
  | e :: r => (head_rep sh b o e * bucket_rep sh b (Verif_hash_find.next_off o e) r)%logic
  end.

Definition bucket_opt (sh : share) (x : cbucket) : mpred :=
  match x with None => emp | Some (b, o, es) => bucket_rep sh b o es end.

Notation hash_at sh bp n h := (@data_at CompSpecs sh thash (bp, Vlong (Int64.repr n)) h).

(** [nginx/ngx_hash_find-ideal] (pre-table, pre-key, pre-name, post-find). *)
Definition ngx_hash_find_spec :=
 DECLARE _ngx_hash_find
  WITH sh : share, h : val, bp : val, tbl : list cbucket, key : Z,
       shn : share, nm : val, s : list byte
  PRE [ tptr thash, tulong, tptr tuchar, tulong ]
    PROP (readable_share sh; readable_share shn; 0 < Zlength tbl;
          0 <= key <= Int64.max_unsigned; table_ok tbl)
    PARAMS (h; Vlong (Int64.repr key); nm; Vlong (Int64.repr (Zlength s)))
    SEP (hash_at sh bp (Zlength tbl) h;
         data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
         iter_sepcon (bucket_opt sh) tbl;
         data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (find_val tbl key s)
    SEP (hash_at sh bp (Zlength tbl) h;
         data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
         iter_sepcon (bucket_opt sh) tbl;
         data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm).

(** ** The two low bits of a value

    [ngx_hash_vtag v] is [(uintptr_t) v & 3], [ngx_hash_vuntag v] is
    [(void * ) ((uintptr_t) v & ~3)].  When block [b] starts at a multiple
    of 8 ([base_aligned8 b], the predicate of [Verif_hash_find]), the low
    bits of the address are those of the offset.  Trusted: CompCert has no
    semantics for masking a pointer. *)

Definition tagof (x : val) : Z :=
  match x with Vptr _ i => Ptrofs.unsigned i mod 4 | _ => 0 end.
Definition untag (x : val) : val :=
  match x with
  | Vptr b i => Vptr b (Ptrofs.repr (Ptrofs.unsigned i - Ptrofs.unsigned i mod 4))
  | _ => x
  end.

Definition ngx_hash_vtag_spec :=
 DECLARE _ngx_hash_vtag
  WITH b : block, i : ptrofs
  PRE [ tptr tvoid ]
    PROP (base_aligned8 b) PARAMS (Vptr b i) SEP ()
  POST [ tulong ]
    PROP () RETURN (vl (tagof (Vptr b i))) SEP ().

Definition ngx_hash_vuntag_spec :=
 DECLARE _ngx_hash_vuntag
  WITH b : block, i : ptrofs
  PRE [ tptr tvoid ]
    PROP (base_aligned8 b) PARAMS (Vptr b i) SEP ()
  POST [ tptr tvoid ]
    PROP () RETURN (untag (Vptr b i)) SEP ().

(** ** A wildcard hash: a tree of [ngx_hash_wildcard_t]

    [WT p bp tbl v kids]: the node at [p], its hash ([buckets] = [bp], the
    table [tbl]), its [value] [v], and the nodes its values with bit 1 set
    point to. *)

Inductive wtree : Type :=
  | WT (p : val) (bp : val) (tbl : list cbucket) (v : val) (kids : list wtree).

#[export] Instance Inhabitant_wtree : Inhabitant wtree := WT nullval nullval [] nullval [].

Definition wt_addr (t : wtree) : val := match t with WT p _ _ _ _ => p end.
Definition wt_val (t : wtree) : val := match t with WT _ _ _ v _ => v end.
Definition wt_tbl (t : wtree) : list cbucket := match t with WT _ _ tbl _ _ => tbl end.
Definition wt_kids (t : wtree) : list wtree := match t with WT _ _ _ _ k => k end.

(** Induction over the nested tree. *)
Fixpoint wtree_ind' (P : wtree -> Prop)
    (H : forall p bp tbl v kids, Forall P kids -> P (WT p bp tbl v kids)) (t : wtree) : P t :=
  match t with
  | WT p bp tbl v kids =>
      H p bp tbl v kids
        ((fix f (ks : list wtree) : Forall P ks :=
            match ks with
            | [] => Forall_nil _
            | k :: ks' => Forall_cons _ (wtree_ind' P H k) (f ks')
            end) kids)
  end.

(** The values stored in a table. *)
Definition tbl_vals (tbl : list cbucket) : list val := map snd (entries val (to_table tbl)).

(** The values with bit 1 clear: data, returned with the bits cleared. *)
Definition data_vals (tbl : list cbucket) : list val :=
  filter (fun x => negb (Z.testbit (tagof x) 1)) (tbl_vals tbl).

(** Some share of the object a non-NULL value points to (the valid-pointer
    test on a returned value needs one, as on a stored value in
    [bucket_rep]). *)
Definition vp_opt (v : val) : mpred := if Val.eq v nullval then emp else valid_pointer v.

Fixpoint wt_rep (sh : share) (t : wtree) : mpred :=
  match t with
  | WT p bp tbl v kids =>
      (data_at sh thash (bp, vl (Zlength tbl)) (field_address thwc (DOT _hash) p) *
       field_at sh thwc (DOT _value) v p *
       data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp *
       iter_sepcon (bucket_opt sh) tbl *
       vp_opt v * iter_sepcon (fun x => valid_pointer (untag x)) (data_vals tbl) *
       fold_right sepcon emp (map (wt_rep sh) kids))%logic
  end.

(** A stored value is a pointer into a block that starts at a multiple of 8;
    a value with bit 1 set points (bits cleared) to a child node. *)
Definition val_ok (kids : list wtree) (x : val) : Prop :=
  exists b i, x = Vptr b i /\ base_aligned8 b /\
    (Z.testbit (tagof x) 1 = true -> In (untag x) (map wt_addr kids)).

Fixpoint wt_ok (t : wtree) : Prop :=
  match t with
  | WT p bp tbl v kids =>
      0 < Zlength tbl /\ table_ok tbl /\ is_pointer_or_null v /\
      Forall (val_ok kids) (tbl_vals tbl) /\
      fold_right and True (map wt_ok kids)
  end.

(** The values a lookup may return: node values and data values. *)
Fixpoint wt_vals (t : wtree) : list val :=
  match t with
  | WT p bp tbl v kids =>
      v :: map untag (data_vals tbl) ++
        concat (map wt_vals kids)
  end.

(** The value of the first child at [a], through [f]. *)
Definition pick (kids : list wtree) (a : val) (f : wtree -> val) : val :=
  fold_right (fun k acc => if Val.eq (wt_addr k) a then f k else acc) nullval kids.

Definition dotb : byte := Byte.repr 46.

(** ** ngx_hash_find_wc_head *)

(** [n]: the loop [while (n) { if (name[n - 1] == '.') break; n--; }] from
    [n = len]: the length of the name up to and including its last dot. *)
Fixpoint lastdot_from (s : list byte) (k : nat) : Z :=
  match k with
  | O => 0
  | S k' => if Byte.eq_dec (Znth (Z.of_nat k') s) dotb then Z.of_nat (S k')
            else lastdot_from s k'
  end.
Definition lastdot (s : list byte) : Z := lastdot_from s (length s).

Definition key_of (s : list byte) : Z := ngx_hash_val (bytes s).

Fixpoint wc_head_m (t : wtree) (s : list byte) {struct t} : val :=
  match t with
  | WT p bp tbl v kids =>
      let n := lastdot s in
      let lab := sublist n (Zlength s) s in
      let x := find_val tbl (key_of lab) lab in
      if Val.eq x nullval then v else
      if Z.testbit (tagof x) 1 then
        (if Z.eqb n 0 then
           (if Z.testbit (tagof x) 0 then nullval
            else fold_right (fun k acc => if Val.eq (wt_addr k) (untag x) then wt_val k else acc)
                   nullval kids)
         else
           fold_right (fun k acc =>
             if Val.eq (wt_addr k) (untag x) then
               (let y := wc_head_m k (sublist 0 (n - 1) s) in
                if Val.eq y nullval then wt_val k else y)
             else acc) nullval kids)
      else if Z.testbit (tagof x) 0 then (if Z.eqb n 0 then nullval else untag x)
      else x
  end.

Definition ngx_hash_find_wc_head_spec :=
 DECLARE _ngx_hash_find_wc_head
  WITH sh : share, t : wtree, shn : share, nm : val, s : list byte
  PRE [ tptr thwc, tptr tuchar, tulong ]
    PROP (readable_share sh; readable_share shn; wt_ok t)
    PARAMS (wt_addr t; nm; vl (Zlength s))
    SEP (wt_rep sh t; data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (wc_head_m t s)
    SEP (wt_rep sh t; data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm).

(** ** ngx_hash_find_wc_tail *)

(** [i]: the loop [for (i = 0; i < len; i++) if (name[i] == '.') break;]:
    the index of the first dot, or [len]. *)
Fixpoint firstdot_from (s : list byte) (i : Z) (k : nat) : Z :=
  match k with
  | O => i
  | S k' => if Byte.eq_dec (Znth i s) dotb then i else firstdot_from s (i + 1) k'
  end.
Definition firstdot (s : list byte) : Z := firstdot_from s 0 (length s).

Fixpoint wc_tail_m (t : wtree) (s : list byte) {struct t} : val :=
  match t with
  | WT p bp tbl v kids =>
      let i := firstdot s in
      if Z.eqb i (Zlength s) then nullval else
      let lab := sublist 0 i s in
      let x := find_val tbl (key_of lab) lab in
      if Val.eq x nullval then v else
      if Z.testbit (tagof x) 1 then
        fold_right (fun k acc =>
          if Val.eq (wt_addr k) (untag x) then
            (let y := wc_tail_m k (sublist (i + 1) (Zlength s) s) in
             if Val.eq y nullval then wt_val k else y)
          else acc) nullval kids
      else x
  end.

(** In a tail hash a value with bit 1 clear has bit 0 clear too
    (ngx_hash_wildcard_init sets bit 0 only after a dot, and a tail name
    never ends with one). *)
Fixpoint tail_tags (t : wtree) : Prop :=
  match t with
  | WT p bp tbl v kids =>
      Forall (fun x => Z.testbit (tagof x) 1 = false -> tagof x = 0) (tbl_vals tbl) /\
      fold_right and True (map tail_tags kids)
  end.

Definition ngx_hash_find_wc_tail_spec :=
 DECLARE _ngx_hash_find_wc_tail
  WITH sh : share, t : wtree, shn : share, nm : val, s : list byte
  PRE [ tptr thwc, tptr tuchar, tulong ]
    PROP (readable_share sh; readable_share shn; wt_ok t; tail_tags t)
    PARAMS (wt_addr t; nm; vl (Zlength s))
    SEP (wt_rep sh t; data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (wc_tail_m t s)
    SEP (wt_rep sh t; data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm).

(** ** ngx_hash_find_combined *)

(** The exact hash: not built ([buckets] NULL, any [size]), or a table. *)
Inductive ehash := ENone (sz : val) | ESome (bp : val) (tbl : list cbucket).

Definition ehash_rep (sh : share) (e : ehash) (h : val) : mpred :=
  match e with
  | ENone sz => data_at sh thash (nullval, sz) h
  | ESome bp tbl =>
      (data_at sh thash (bp, vl (Zlength tbl)) h *
       data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp *
       iter_sepcon (bucket_opt sh) tbl)%logic
  end.

Definition ehash_ok (e : ehash) : Prop :=
  match e with
  | ENone sz => True
  | ESome bp tbl => 0 < Zlength tbl /\ table_ok tbl
  end.

Definition exact_m (e : ehash) (key : Z) (s : list byte) : val :=
  match e with ENone _ => nullval | ESome _ tbl => find_val tbl key s end.

Definition wt_opt_addr (o : option wtree) : val :=
  match o with None => nullval | Some t => wt_addr t end.

Definition wt_opt_rep (sh : share) (o : option wtree) : mpred :=
  match o with None => emp | Some t => wt_rep sh t end.

Definition wt_opt_ok (o : option wtree) : Prop :=
  match o with None => True | Some t => wt_ok t end.

(** A combined hash: the exact hash, [wc_head], [wc_tail]. *)
Record comb := Comb { c_exact : ehash; c_head : option wtree; c_tail : option wtree }.

Definition comb_rep (sh : share) (C : comb) (h : val) : mpred :=
  (ehash_rep sh (c_exact C) (field_address tcomb (DOT _hash) h) *
   field_at sh tcomb (DOT _wc_head) (wt_opt_addr (c_head C)) h *
   field_at sh tcomb (DOT _wc_tail) (wt_opt_addr (c_tail C)) h *
   wt_opt_rep sh (c_head C) * wt_opt_rep sh (c_tail C))%logic.

Definition comb_ok (C : comb) : Prop :=
  ehash_ok (c_exact C) /\ wt_opt_ok (c_head C) /\ wt_opt_ok (c_tail C) /\
  match c_tail C with None => True | Some t => tail_tags t end.

Definition comb_m (C : comb) (key : Z) (s : list byte) : val :=
  let x := exact_m (c_exact C) key s in
  if Val.eq x nullval then
    (if Z.eqb (Zlength s) 0 then nullval else
     let y := match c_head C with None => nullval | Some t => wc_head_m t s end in
     if Val.eq y nullval then
       match c_tail C with None => nullval | Some t => wc_tail_m t s end
     else y)
  else x.

(** The values a combined lookup may return. *)
Definition comb_vals (C : comb) : list val :=
  match c_exact C with ENone _ => [] | ESome _ tbl => tbl_vals tbl end ++
  match c_head C with None => [] | Some t => wt_vals t end ++
  match c_tail C with None => [] | Some t => wt_vals t end.

Definition ngx_hash_find_combined_spec :=
 DECLARE _ngx_hash_find_combined
  WITH sh : share, h : val, C : comb, key : Z, shn : share, nm : val, s : list byte
  PRE [ tptr tcomb, tulong, tptr tuchar, tulong ]
    PROP (readable_share sh; readable_share shn; comb_ok C; 0 <= key <= Int64.max_unsigned)
    PARAMS (h; Vlong (Int64.repr key); nm; vl (Zlength s))
    SEP (comb_rep sh C h; data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (comb_m C key s)
    SEP (comb_rep sh C h; data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm).
