(** * HF-II-B, fields (HF51, HF52, HF53, HF55, HF56; RFC 9110 §5.1 to §5.5)

    A section is a list of field lines; everything the protocol reads
    from it goes through [Spec.field_values]: the values of one name in
    order, whatever its case.  [std] says of each field of RFC 9110 and
    9111 whether it is a list, and whether it may be sent in trailers.

    - [Takes]: from the octets of a line to the value, or a refusal;
    - [Combines]: lines of one name into one; the generic list reading is
      kept ([combine_elems]), and any reading that is [CombineOk]
      ([combine_reads]); [LinesOk]: when a sender may repeat a name;
    - [unknown_req_forwarded], [ignore_unknown]: extension fields;
    - [ServerLimit]: lines, combined values and sections that are too
      large; [ClientDrops], [DropContract]: what a client may leave out. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono SpRun Response H1Ser Proxy Conditional Range Cache Origin Server ClientReq SenderRules
  HFContext HFConditional HFProcessing HFStatus HFMethod HFUri HFResource HFVia HFSyntax HFProxy.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Names (§5.1) *)
Definition SameName (n m : bytes) : Prop := lower n = lower m.
Definition name_ok (n : bytes) : bool := matchb field_name n.
(** A section says the same however its names are spelled. *)
Definition Respelled : list field -> list field -> Prop := Forall2 (fun f g => SameName (fst f) (fst g) /\ snd f = snd g).
Theorem names_case fs gs : Respelled fs gs -> forall n, field_values n fs = field_values n gs.
Proof.
  intros R n. unfold field_values. induction R as [|f g fs gs [N V] _ IH]; [reflexivity|]. cbn [filter]. rewrite N. destruct (bytes_eqb _ _); [cbn [map]; rewrite V, IH; reflexivity|exact IH].
Qed.

(** ** Definitions of fields (§5.3, §5.5, §6.5.1)

    [KLines]: Set-Cookie, which repeats without being a list (§5.3).
    [d_merge]: how the definition merges a trailer value into the header
    section, from the values there and the new one to the values after;
    no field of RFC 9110 has that. *)
Inductive kind := KList | KSingle | KLines.
Record fdef := mkDef { d_kind : kind; d_trailer : bool; d_merge : option (list bytes -> bytes -> list bytes) }.
Definition defs := bytes -> option fdef.   (* by the name in lower case *)

Definition std_lists : list bytes :=
  [B "accept"; B "accept-charset"; B "accept-encoding"; B "accept-language"; B "accept-ranges"; B "allow"; B "authentication-info"; B "cache-control";
   B "connection"; B "content-encoding"; B "content-language"; B "expect"; B "if-match"; B "if-none-match"; B "keep-alive"; B "pragma"; B "proxy-authenticate";
   B "proxy-authentication-info"; B "proxy-connection"; B "te"; B "trailer"; B "transfer-encoding"; B "upgrade"; B "vary"; B "via"; B "www-authenticate"].
Definition std_single : list bytes :=
  [B "age"; B "authorization"; B "content-length"; B "content-location"; B "content-range"; B "content-type"; B "date"; B "etag"; B "expires"; B "from"; B "host";
   B "if-modified-since"; B "if-range"; B "if-unmodified-since"; B "last-modified"; B "location"; B "max-forwards"; B "proxy-authorization"; B "range"; B "referer";
   B "retry-after"; B "server"; B "user-agent"].
(** ETag (§8.8.3) and Accept-Ranges (§14.3) may be sent in trailers, and
    Authentication-Info and Proxy-Authentication-Info when the
    authentication scheme allows it (§11.6.3, §11.7.3): [au]. *)
Definition auth_info (n : bytes) : bool := bytes_eqb n (B "authentication-info") || bytes_eqb n (B "proxy-authentication-info").
Definition std (au : bool) : defs := fun n =>
  if mem n std_lists then Some (mkDef KList (bytes_eqb n (B "accept-ranges") || (au && auth_info n)) None)
  else if mem n std_single then Some (mkDef KSingle (bytes_eqb n (B "etag")) None)
  else if bytes_eqb n (B "set-cookie") then Some (mkDef KLines false None)
  else None.
Theorem std_disjoint : forallb (fun n => negb (mem n std_single)) std_lists = true /\ NoDup (std_lists ++ std_single).
Proof.
  split; [vm_compute; reflexivity|].
  assert (H : forall l, (fix nd l := match l with [] => true | x :: r => negb (mem x r) && nd r end) l = true -> NoDup l).
  { induction l as [|x l IH]; intros E; [constructor|]. apply andb_true_iff in E as [A E]. constructor; [|exact (IH E)]. intros I. apply mem_In in I. rewrite I in A. discriminate A. }
  apply H. vm_compute. reflexivity.
Qed.

(** ** Values (§5.5) *)

(** CR, LF and NUL are never part of a value; other controls are invalid
    too but may be kept. *)
Definition is_bad (b : byte) : bool := byte_eqb b CR || byte_eqb b LF || byte_eqb b Byte.x00.
Definition is_ctl (b : byte) : bool := matchb ctl_other [b].
Definition cure (b : byte) : byte := if is_bad b then SP else b.
(** What becomes of the octets [raw] between the delimiters of a line.  A
    recipient that keeps a control or replaces a bad octet may do so; one
    that refuses the message needs such an octet to do it. *)
Inductive Takes (raw : bytes) : option bytes -> Prop :=
| TK_value : Takes raw (Some (trim (map cure raw)))
| TK_refuse b : In b raw -> is_bad b = true \/ is_ctl b = true -> Takes raw None.
Lemma cure_id raw : (forall b, In b raw -> is_bad b = false) -> map cure raw = raw.
Proof. intros H. induction raw as [|b l IH]; [reflexivity|]. cbn [map]. unfold cure at 1. rewrite (H b (or_introl eq_refl)), IH; [reflexivity|]. intros c I. apply H. right. exact I. Qed.
(** A legal value has one reading: without the white space around it. *)
Theorem takes_legal raw o : (forall b, In b raw -> is_bad b = false /\ is_ctl b = false) -> Takes raw o -> o = Some (trim raw).
Proof. intros H [|b I [X|X]]; [rewrite cure_id by (intros b I; apply H; exact I); reflexivity|destruct (H b I); congruence..]. Qed.
(** Whatever is taken, no CR, LF or NUL is in it. *)
Theorem takes_clean raw v : Takes raw (Some v) -> forall b, In b v -> is_bad b = false.
Proof.
  intros T b I. inversion T; subst. destruct (trim_parts (map cure raw)) as (o1 & o2 & _ & _ & E). assert (J : In b (map cure raw)) by (rewrite E; apply in_or_app; right; apply in_or_app; left; exact I).
  apply in_map_iff in J as (c & <- & _). unfold cure. destruct (is_bad c) eqn:X; [reflexivity|exact X].
Qed.
(** Octets of 0x80 and above come through as they are. *)
Theorem takes_opaque raw v : Takes raw (Some v) -> filter (fun b => 128 <=? bnat b) v = filter (fun b => 128 <=? bnat b) raw.
Proof.
  intros T. inversion T; subst. destruct (trim_parts (map cure raw)) as (o1 & o2 & B1 & B2 & E).
  assert (N : forall o, Blank o -> filter (fun b => 128 <=? bnat b) o = []).
  { induction 1 as [|b o X _ IH]; [reflexivity|]. cbn [filter]. replace (128 <=? bnat b) with false; [exact IH|]. destruct b; vm_compute in X; try discriminate X; reflexivity. }
  transitivity (filter (fun b => 128 <=? bnat b) (map cure raw)); [rewrite E at 2; rewrite !filter_app, (N o1 B1), (N o2 B2), app_nil_r; reflexivity|].
  clear. induction raw as [|b l IH]; [reflexivity|]. cbn [map filter]. rewrite IH. unfold cure. destruct (is_bad b) eqn:X; [|reflexivity].
  replace (128 <=? bnat b) with false; [reflexivity|]. destruct b; vm_compute in X; try discriminate X; reflexivity.
Qed.

(** The HTTP/1.1 reader is one that follows this, with every profile. *)
Theorem line_takes p pos n raw : match flush p pos (Some (n, raw)) with Some fs => exists v, fs = [(n, v)] /\ Takes raw (Some v) | None => Takes raw None end.
Proof.
  unfold flush. assert (OKB : forall v, matchb (frule p pos) v = true -> forall b, In b v -> is_bad b = false).
  { intros v M b I. apply matchb_spec in M. assert (F : Forall (fun b => negb (is_bad b) = true) v).
    { unfold frule in M. destruct (ctl_ok p pos); [apply (alpha_ok_sound _ field_line_rest_ctl)|apply (alpha_ok_sound _ field_line_rest)]; (exact M || (vm_compute; reflexivity)). }
    rewrite Forall_forall in F. apply negb_true_iff. exact (F b I). }
  assert (CV : matchb (frule p pos) (fvalue p pos raw) = true -> fvalue p pos raw = map cure raw).
  { intros M. pose proof (OKB _ M) as H. unfold fvalue in *. destruct (nul_sp p pos); [|symmetry; apply cure_id; exact H].
    apply map_ext_in. intros b I. pose proof (H _ (in_map _ _ _ I)) as X. unfold sub_byte, cure in *. destruct (byte_eqb b Byte.x00) eqn:Z; [apply byte_eqb_eq in Z; subst b; reflexivity|]. rewrite X. reflexivity. }
  destruct (matchb (frule p pos) (fvalue p pos raw)) eqn:M; [exists (trim (fvalue p pos raw)); split; [reflexivity|]; rewrite (CV eq_refl); constructor|].
  destruct (existsb (fun b => is_bad b || is_ctl b) raw) eqn:X; [apply existsb_exists in X as (b & I & X); apply orb_true_iff in X; exact (TK_refuse raw b I X)|]. exfalso.
  assert (L : forall b, In b raw -> is_bad b = false /\ is_ctl b = false).
  { intros b I. destruct (is_bad b || is_ctl b) eqn:Y; [|apply orb_false_iff; exact Y]. rewrite <- X. exfalso. assert (T : existsb (fun b => is_bad b || is_ctl b) raw = true) by (apply existsb_exists; eauto). congruence. }
  assert (V : fvalue p pos raw = raw).
  { unfold fvalue. destruct (nul_sp p pos); [|reflexivity]. rewrite <- (map_id raw) at 2. apply map_ext_in. intros b I. destruct (L b I) as [A _]. unfold sub_byte. destruct (byte_eqb b Byte.x00) eqn:Z; [apply byte_eqb_eq in Z; subst b; discriminate A|reflexivity]. }
  rewrite V in M. assert (G : matches field_line_rest raw).
  { apply (flr_g_all field_vchar raw vchar_not_ws). apply Forall_forall. intros b I. destruct (L b I) as [X1 X2]. clear - X1 X2. destruct b; vm_compute in X1, X2 |- *; first [reflexivity|discriminate]. }
  assert (G' : matchb (frule p pos) raw = true); [|congruence]. apply matchb_spec. unfold frule. destruct (ctl_ok p pos); [|exact G]. exact (flr_ctl_sub raw G).
Qed.

(** ** Several lines of one name (§5.2, §5.3) *)

(** The combined value: the lines in order, with ", " between. *)
Definition combined (n : bytes) (fs : list field) : bytes := join_list (field_values n fs).
(** A value whose quotes are closed: what follows it is outside them. *)
Abbreviation Closed := (Whole COMMA).
Lemma split_app a b : Closed a -> split_list (a ++ COMMA :: b) = split_list a ++ split_list b.
Proof.
  intros A. rewrite !qsplit_comma, A, sep_split, onto_cons, app_nil_r. rewrite <- (app_nil_r a) at 2. rewrite A. cbn [qsplit]. rewrite onto_cons, app_nil_r. reflexivity.
Qed.
Lemma split_sp b : exists h t, split_list b = h :: t /\ split_list (SP :: b) = (SP :: h) :: t.
Proof.
  destruct (split_list b) as [|h t] eqn:E; [exfalso; exact (split_aux_nonnil _ _ _ E)|]. exists h, t. split; [reflexivity|]. unfold split_list in *. cbn [split_list_aux].
  change (byte_eqb SP COMMA) with false. change (byte_eqb SP x22) with false. cbv iota. rewrite E. reflexivity.
Qed.
Lemma elems_join a b : Closed a -> list_elems [a ++ [COMMA; SP] ++ b] = list_elems [a; b].
Proof.
  intros A. unfold list_elems. cbn [flat_map]. rewrite !app_nil_r. change (a ++ [COMMA; SP] ++ b) with (a ++ COMMA :: SP :: b). rewrite (split_app a (SP :: b) A).
  destruct (split_sp b) as (h & t & -> & ->). rewrite !map_app, !filter_app. f_equal.
Qed.
(** Its members are those of the lines, in order. *)
Theorem combined_elems n fs : Forall Closed (field_values n fs) -> list_elems [combined n fs] = list_elems (field_values n fs).
Proof.
  unfold combined. induction 1 as [|a l A _ IH]; [reflexivity|]. destruct l as [|b l]; [reflexivity|]. change (join_list (a :: b :: l)) with (a ++ [COMMA; SP] ++ join_list (b :: l)).
  rewrite (elems_join _ _ A). change (a :: b :: l) with ([a] ++ (b :: l)). change [a; join_list (b :: l)] with ([a] ++ [join_list (b :: l)]). unfold list_elems in *. rewrite !flat_map_app, !map_app, !filter_app, IH. reflexivity.
Qed.
(** An open quote swallows the next line. *)
Example open_quote : list_elems [B """a"; B "b"] = [B """a"; B "b"] /\ list_elems [B """a" ++ [COMMA; SP] ++ B "b"] = [B """a, b"].
Proof. split; vm_compute; reflexivity. Qed.

(** What a recipient MAY do, §5.3: append a line to the earlier one of
    that name.  Set-Cookie is the exception. *)
Inductive Combines (d : defs) : list field -> list field -> Prop :=
| CB_same fs : Combines d fs fs
| CB_step n m a b l1 l2 l3 fs' : SameName n m -> Closed a -> field_values (lower n) l2 = [] -> (forall k, d (lower n) = Some k -> d_kind k <> KLines) ->
    Combines d (l1 ++ (n, a ++ [COMMA; SP] ++ b) :: l2 ++ l3) fs' -> Combines d (l1 ++ (n, a) :: l2 ++ (m, b) :: l3) fs'.
Lemma fv_app n a b : field_values n (a ++ b) = field_values n a ++ field_values n b.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.
Lemma fv_cons n m v fs : field_values n ((m, v) :: fs) = (if bytes_eqb (lower m) n then [v] else []) ++ field_values n fs.
Proof. unfold field_values. cbn [filter fst]. destruct (bytes_eqb _ _); reflexivity. Qed.
Lemma elems_app a b : list_elems (a ++ b) = list_elems a ++ list_elems b.
Proof. unfold list_elems. rewrite flat_map_app, map_app, filter_app. reflexivity. Qed.
(** The generic reading of a list, [list_elems], gives the same members in
    the same order; and a name on one line keeps its value.  That is all
    this says: whether the meaning of a field is kept depends on how its
    definition reads the lines, see [CombineOk]. *)
Theorem combine_elems d fs fs' : Combines d fs fs' -> forall n, list_elems (field_values n fs') = list_elems (field_values n fs) /\
  (length (field_values n fs) <= 1 -> field_values n fs' = field_values n fs).
Proof.
  induction 1 as [fs|n m a b l1 l2 l3 fs' N A E _ _ IH]; [auto|]. intros k. destruct (IH k) as [H1 H2]. rewrite fv_app, fv_cons, fv_app in H1, H2.
  rewrite fv_app, fv_cons, fv_app, fv_cons. unfold SameName in N. rewrite <- N. destruct (bytes_eqb (lower n) k) eqn:K.
  - apply bytes_eqb_eq in K. subst k. rewrite E in *. cbn [List.app] in *. split; [|rewrite length_app; cbn; lia].
    rewrite H1, !elems_app. f_equal. set (R := field_values (lower n) l3). pose proof (elems_join a b A) as J.
    exact (eq_trans (elems_app [_] R) (eq_trans (f_equal (fun z => z ++ list_elems R) J) (eq_sym (elems_app [a; b] R)))).
  - cbn [List.app] in *. auto.
Qed.
(** The contract with the definition of a field: its [read]ing does not see
    the difference between two lines and their combination.  Every reading
    of the members does ([generic_ok]); one with a grammar of its own has
    to be shown to. *)
Definition CombineOk {V : Type} (read : list bytes -> V) : Prop :=
  forall l1 a b l2, Closed a -> read (l1 ++ (a ++ [COMMA; SP] ++ b) :: l2) = read (l1 ++ a :: b :: l2).
Theorem generic_ok {V : Type} (g : list bytes -> V) : CombineOk (fun vs => g (list_elems vs)).
Proof.
  intros l1 a b l2 A. f_equal. rewrite !elems_app. f_equal. change (list_elems ([a ++ [COMMA; SP] ++ b] ++ l2) = list_elems ([a; b] ++ l2)).
  rewrite !elems_app. f_equal. exact (elems_join a b A).
Qed.
Theorem combine_reads {V : Type} d (read : list bytes -> V) fs fs' : CombineOk read -> Combines d fs fs' ->
  forall n, read (field_values n fs') = read (field_values n fs).
Proof.
  intros R. induction 1 as [fs|n m a b l1 l2 l3 fs' N A E _ _ IH]; [reflexivity|]. intros k. rewrite IH.
  rewrite !fv_app, !fv_cons, !fv_app, ?fv_cons. unfold SameName in N. rewrite <- N. destruct (bytes_eqb (lower n) k) eqn:K; [|reflexivity].
  apply bytes_eqb_eq in K. subst k. rewrite E. exact (R _ a b _ A).
Qed.
Corollary combine_options d fs fs' : Combines d fs fs' -> conn_options fs' = conn_options fs.
Proof. intros C. exact (combine_reads d (fun vs => map lower (list_elems vs)) fs fs' (generic_ok (map lower)) C s_connection). Qed.
(** A reading that takes the first line, as for a field with one value, or
    each line by itself, as for cookies, is not of that kind. *)
Example not_combine_ok : ~ CombineOk (hd (@nil byte)) /\ ~ CombineOk (fun vs : list bytes => vs).
Proof. split; intros H; specialize (H [] (B "a") (B "b") [] ltac:(vm_compute; reflexivity)); vm_compute in H; discriminate H. Qed.
(** The order of lines of different names does not matter; that of lines
    of one name does. *)
Theorem swap_other l1 l2 f g : ~ SameName (fst f) (fst g) -> forall n, field_values n (l1 ++ f :: g :: l2) = field_values n (l1 ++ g :: f :: l2).
Proof.
  intros N n. destruct f as [a x], g as [b y]. rewrite !fv_app, !fv_cons. f_equal. destruct (bytes_eqb (lower a) n) eqn:A, (bytes_eqb (lower b) n) eqn:C; try reflexivity.
  apply bytes_eqb_eq in A, C. exfalso. apply N. unfold SameName. cbn [fst]. congruence.
Qed.
Example order_counts : field_values (B "a") [(B "A", B "1"); (B "a", B "2")] <> field_values (B "a") [(B "a", B "2"); (B "A", B "1")].
Proof. vm_compute. discriminate. Qed.
(** Two cookies on one line are not two cookies: their dates have commas. *)
Example cookies_not_combined : let v := [B "a=1; Expires=Wed, 09 Jun 2027 10:18:14 GMT"; B "b=2"] in
  length v = 2 /\ length (list_elems [join_list v]) = 3 /\
  forall fs', Combines (std false) (map (pair (B "Set-Cookie")) v) fs' -> fs' = map (pair (B "Set-Cookie")) v.
Proof.
  cbv zeta. split; [reflexivity|]. split; [vm_compute; reflexivity|]. intros fs' C. cbn [map] in C. remember [_; _] as fs eqn:E in C. destruct C as [fs|n m a b l1 l2 l3 fs' _ _ _ K _]; [exact E|exfalso].
  assert (n = B "Set-Cookie") as ->.
  { assert (I : In (n, a) (l1 ++ (n, a) :: l2 ++ (m, b) :: l3)) by (apply in_or_app; right; left; reflexivity). rewrite E in I. destruct I as [I|[I|[]]]; injection I; congruence. }
  exact (K (mkDef KLines false None) ltac:(vm_compute; reflexivity) eq_refl).
Qed.

(** *** The sender (§5.3)

    A name may be repeated only if its definition allows a list, or is
    the exception; for a field it does not know it cannot tell. *)
Definition repeats (d : defs) (n : bytes) : bool := match d n with Some k => match d_kind k with KSingle => false | _ => true end | None => false end.
Definition LinesOk (d : defs) (fs : list field) : Prop := forall n, 2 <= length (field_values n fs) -> repeats d n = true.
Definition lines_ok (d : defs) (fs : list field) : bool := forallb (fun f => (length (field_values (lower (fst f)) fs) <=? 1) || repeats d (lower (fst f))) fs.
Theorem lines_ok_iff d fs : lines_ok d fs = true <-> LinesOk d fs.
Proof.
  unfold lines_ok. rewrite forallb_forall. split.
  - intros H n L. destruct (field_values n fs) as [|v l] eqn:E; [cbn in L; lia|]. assert (I : In v (field_values n fs)) by (rewrite E; left; reflexivity).
    apply in_map_iff in I as (f & _ & I). apply filter_In in I as [I N]. apply bytes_eqb_eq in N. specialize (H f I). rewrite N, E in H. apply orb_true_iff in H as [H|H]; [apply Nat.leb_le in H; lia|exact H].
  - intros H f I. destruct (length (field_values (lower (fst f)) fs) <=? 1) eqn:L; [reflexivity|]. apply Nat.leb_gt in L. apply H. lia.
Qed.
(** Appending a line keeps the rule if the name is new or repeats. *)
Theorem append_line d fs n v : LinesOk d fs -> field_values (lower n) fs = [] \/ repeats d (lower n) = true -> LinesOk d (fs ++ [(n, v)]).
Proof.
  intros L H k K. rewrite fv_app, fv_cons in K. destruct (bytes_eqb (lower n) k) eqn:E; [|cbn in K; rewrite app_nil_r in K; exact (L k K)].
  apply bytes_eqb_eq in E. subst k. destruct H as [H|H]; [rewrite H in K; cbn in K; lia|exact H].
Qed.

(** ** Fields a recipient does not know (§5.1, §16.3) *)
Definition known (d : defs) (n : bytes) : bool := match d n with Some _ => true | None => false end.
Definition drop_unknown (d : defs) (fs : list field) : list field := filter (fun f => known d (lower (fst f))) fs.
(** To ignore them is to act as if they were not there. *)
Definition Ignores {T : Type} (d : defs) (f : list field -> T) : Prop := forall fs, f (drop_unknown d fs) = f fs.
Lemma known_values d fs n : known d n = true -> field_values n (drop_unknown d fs) = field_values n fs.
Proof.
  intros K. unfold field_values, drop_unknown. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter]. destruct (known d (lower (fst f))) eqn:F; cbn [filter]; destruct (bytes_eqb (lower (fst f)) n) eqn:E; cbn [map]; rewrite ?IH; try reflexivity.
  apply bytes_eqb_eq in E. congruence.
Qed.
(** Whatever goes by the values of fields it knows does. *)
Theorem ignore_unknown {T : Type} d ns (f : list field -> T) : forallb (known d) ns = true ->
  (forall fs fs', (forall n, In n ns -> field_values n fs = field_values n fs') -> f fs = f fs') -> Ignores d f.
Proof. intros K H fs. apply H. intros n I. apply known_values. rewrite forallb_forall in K. exact (K n I). Qed.
(** So the parts of the protocol that read fields: the conditions, the
    connection options, expectations and the body length. *)
Theorem protocol_ignores au now : Ignores (std au) conn_options /\ Ignores (std au) im_field /\ Ignores (std au) inm_field /\ Ignores (std au) (if_range_field now) /\
  Ignores (std au) (date_field now s_if_modified_since) /\ Ignores (std au) (date_field now s_if_unmodified_since) /\ Ignores (std au) (field_values s_range) /\
  Ignores (std au) (elems_lower s_expect) /\ Ignores (std au) (field_values s_content_length) /\ Ignores (std au) (field_values s_transfer_encoding) /\ Ignores (std au) (field_values s_host).
Proof.
  assert (V : forall n, mem n (std_lists ++ std_single) = true -> forall fs, field_values n (drop_unknown (std au) fs) = field_values n fs).
  { intros n M fs. apply known_values. unfold known, std. unfold mem in M. rewrite existsb_app in M. unfold mem. apply orb_true_iff in M as [M|M]; [rewrite M; reflexivity|]. destruct (existsb _ std_lists); [reflexivity|]. rewrite M. reflexivity. }
  assert (V' : forall n, mem n (std_lists ++ std_single) = true -> Ignores (std au) (field_values n)) by (intros n M fs; exact (V n M fs)).
  split; [intros fs; unfold conn_options; rewrite V by (vm_compute; reflexivity); reflexivity|].
  split; [intros fs; unfold im_field; rewrite V by (vm_compute; reflexivity); reflexivity|].
  split; [intros fs; unfold inm_field; rewrite V by (vm_compute; reflexivity); reflexivity|].
  split; [intros fs; unfold if_range_field; rewrite V by (vm_compute; reflexivity); reflexivity|].
  do 2 (split; [intros fs; unfold date_field; rewrite V by (vm_compute; reflexivity); reflexivity|]).
  split; [apply V'; vm_compute; reflexivity|].
  split; [intros fs; unfold elems_lower; rewrite V by (vm_compute; reflexivity); reflexivity|].
  split; [apply V'; vm_compute; reflexivity|]. split; apply V'; vm_compute; reflexivity.
Qed.

(** A proxy passes them on, in order, unless Connection names them or it
    is configured otherwise. *)
Lemma unknown_end_to_end au px opts n : std au n = None -> ~ In n opts -> px_blocks px n = false -> EndToEnd px remade_req opts n /\ EndToEnd px remade_resp opts n.
Proof.
  intros U O K. assert (N : forall m, known (std au) m = true -> m <> n) by (intros m X ->; unfold known in X; rewrite U in X; discriminate X).
  assert (H : forall l, forallb (known (std au)) l = true -> ~ In n l) by (intros l F I; rewrite forallb_forall in F; exact (N n (F n I) eq_refl)).
  repeat split; try assumption; apply H; destruct au; vm_compute; reflexivity.
Qed.
Theorem unknown_req_forwarded au lv px q q' n : FwdReq lv px q q' -> std au n = None -> px_blocks px n = false -> ~ In n (conn_options (req_fields q)) ->
  field_values n (req_fields q') = field_values n (req_fields q).
Proof. intros F U K O. apply (fq_fields _ _ _ _ F). exact (proj1 (unknown_end_to_end au px _ n U O K)). Qed.
Theorem unknown_resp_forwarded au lv px m r r' n : FwdResp lv px m r r' -> std au n = None -> px_blocks px n = false -> ~ In n (conn_options (rsp_fields r)) ->
  field_values n (rsp_fields r') = field_values n (rsp_fields r).
Proof. intros F U K O. apply (fr_fields _ _ _ _ _ F). exact (proj2 (unknown_end_to_end au px _ n U O K)). Qed.

(** ** Limits (§4.1, §5.4)

    There are none in the protocol; an implementation has its own, of
    three lengths.
    - a line: the octets of its name and value.  The colon, the white
      space around the value and the line end belong to the syntax of
      HTTP/1.1 and are not counted;
    - a field value: that of §5.2, all lines of the name combined.  A
      separator counts as the two octets of comma SP, which is how
      [Combines] writes it ([value_size]);
    - a section: all its lines. *)
Record limits := mkLimits { lm_line : nat; lm_value : nat; lm_section : nat; lm_uri : nat }.
Definition line_size (f : field) : nat := length (fst f) + length (snd f).
Definition line_fits (lm : limits) (f : field) : bool := line_size f <=? lm_line lm.
Definition value_fits (lm : limits) (fs : list field) (n : bytes) : bool := length (combined n fs) <=? lm_value lm.
Definition section_fits (lm : limits) (fs : list field) : bool := list_sum (map line_size fs) <=? lm_section lm.
Definition fits (lm : limits) (fs : list field) : bool :=
  forallb (line_fits lm) fs && forallb (fun f => value_fits lm fs (lower (fst f))) fs && section_fits lm fs.
Theorem value_size n fs : length (combined n fs) = list_sum (map (@length byte) (field_values n fs)) + 2 * (length (field_values n fs) - 1).
Proof.
  unfold combined. induction (field_values n fs) as [|a l IH]; [reflexivity|]. destruct l as [|b l]; [cbn; lia|].
  change (join_list (a :: b :: l)) with (a ++ [COMMA; SP] ++ join_list (b :: l)). rewrite !length_app, IH. cbn. lia.
Qed.
(** Every name, not only those of the lines: the value of another is empty. *)
Theorem fits_iff lm fs : fits lm fs = true <->
  (forall f, In f fs -> line_size f <= lm_line lm) /\ (forall n, length (combined n fs) <= lm_value lm) /\ list_sum (map line_size fs) <= lm_section lm.
Proof.
  unfold fits, line_fits, value_fits, section_fits. rewrite !andb_true_iff, !forallb_forall, Nat.leb_le. split.
  - intros [[L V] T]. split; [intros f I; apply Nat.leb_le; exact (L f I)|]. split; [|exact T]. intros n.
    destruct (field_values n fs) as [|v l] eqn:E; [unfold combined; rewrite E; cbn; lia|].
    assert (I : In v (field_values n fs)) by (rewrite E; left; reflexivity). apply in_map_iff in I as (f & _ & I). apply filter_In in I as [I N]. apply bytes_eqb_eq in N.
    specialize (V f I). rewrite N in V. apply Nat.leb_le. exact V.
  - intros (L & V & T). split; [split|exact T]; intros f I; apply Nat.leb_le; auto.
Qed.
(** A server does not process a request beyond any of its limits, least of
    all without the fields that are too large: it answers with a 4xx. *)
Inductive ServerLimit (lm : limits) (fs : list field) : option nat -> Prop :=
| SL_ok : fits lm fs = true -> ServerLimit lm fs None
| SL_large st : fits lm fs = false -> 400 <= st < 500 -> ServerLimit lm fs (Some st).
Theorem limit_decided lm fs : exists o, ServerLimit lm fs o /\ (o = None <-> fits lm fs = true).
Proof. destruct (fits lm fs) eqn:F; [exists None; split; [constructor; exact F|tauto]|exists (Some 431); split; [constructor; [exact F|lia]|split; discriminate]]. Qed.
(** Each line is small, and so is the section; the value is not. *)
Example value_too_large : let lm := mkLimits 10 10 100 100 in let fs := [(B "X", B "aaaaaa"); (B "x", B "bbbbbb")] in
  forallb (line_fits lm) fs = true /\ section_fits lm fs = true /\ forallb (fun f => length (snd f) <=? lm_value lm) fs = true /\
  length (combined (B "x") fs) = 14 /\ ~ ServerLimit lm fs None.
Proof. cbv zeta. repeat split; try (vm_compute; reflexivity). intros H. inversion H as [F|]. vm_compute in F. discriminate F. Qed.

(** *** What a client may leave out (§5.4)

    It MAY discard a line that is larger than it wishes to process, or
    truncate it, if neither the framing nor the meaning of the response
    changes.  What a response means to the client is not said here; [same]
    is its judgement, and [DropContract] is what the judgement must
    satisfy.  Discarding and truncating are two permissions: a field one
    can do without may still say something else when cut ([cut_is_not_drop]). *)
Inductive ClientDrops (may_drop : bytes -> bool) (may_cut : bytes -> bytes -> bytes -> bool) (lm : limits) : list field -> list field -> Prop :=
| CD_nil : ClientDrops may_drop may_cut lm [] []
| CD_keep f fs fs' : ClientDrops may_drop may_cut lm fs fs' -> ClientDrops may_drop may_cut lm (f :: fs) (f :: fs')
| CD_drop f fs fs' : line_fits lm f = false -> may_drop (lower (fst f)) = true -> ClientDrops may_drop may_cut lm fs fs' -> ClientDrops may_drop may_cut lm (f :: fs) fs'
| CD_cut n v w fs fs' : line_fits lm (n, v ++ w) = false -> may_cut (lower n) v w = true -> ClientDrops may_drop may_cut lm fs fs' ->
    ClientDrops may_drop may_cut lm ((n, v ++ w) :: fs) ((n, v) :: fs').
Definition framing_names : list bytes := [s_content_length; s_transfer_encoding; s_connection; s_upgrade].
(** Response fields of RFC 9110 and 9111 on which the response semantics
    rest, by what they say. *)
Definition meaning_names : list bytes :=
  [(* what the content is, §8.3 to §8.7, §14.4 *)
   B "content-encoding"; B "content-language"; B "content-location"; B "content-range"; B "content-type";
   (* which representation it is, for later conditions, §8.8 *) B "etag"; B "last-modified";
   (* what to do next, §10.2.1 to §10.2.3, §15.5.6 *) B "allow"; B "location"; B "retry-after";
   (* how to authenticate, and who answered, §11.6, §11.7 *) B "authentication-info"; B "proxy-authenticate"; B "proxy-authentication-info"; B "www-authenticate";
   (* selection, age and reuse, §6.6.1, §12.5.5, RFC 9111 §5 *) B "age"; B "cache-control"; B "date"; B "expires"; B "vary"].
(** The others there: they describe the server, the path or an offer the
    client is free not to use (§14.3, §10.2.4, §7.6.3, §6.6.2). *)
Definition advisory_names : list bytes := [B "accept-ranges"; B "server"; B "trailer"; B "via"].
Definition protected_names : list bytes := framing_names ++ meaning_names.
Record DropContract (same : list field -> list field -> Prop) (may_drop : bytes -> bool) (may_cut : bytes -> bytes -> bytes -> bool) : Prop := mkDropContract {
  dc_refl : forall fs, same fs fs;
  dc_trans : forall a b c, same a b -> same b c -> same a c;
  (* it is at least as fine as the protected fields *)
  dc_protected : forall fs fs', same fs fs' -> forall n, In n protected_names -> field_values n fs = field_values n fs';
  (* what is left out, or cut, makes no difference, wherever it stood *)
  dc_drop : forall l1 n v l2, may_drop (lower n) = true -> same (l1 ++ (n, v) :: l2) (l1 ++ l2);
  dc_cut : forall l1 n v w l2, may_cut (lower n) v w = true -> same (l1 ++ (n, v ++ w) :: l2) (l1 ++ (n, v) :: l2)
}.
Theorem drops_same same dr cu lm fs fs' : DropContract same dr cu -> ClientDrops dr cu lm fs fs' -> same fs fs'.
Proof.
  intros C D. enough (G : forall l, same (l ++ fs) (l ++ fs')) by exact (G []).
  induction D as [|f fs fs' _ IH|[n v] fs fs' _ K _ IH|n v w fs fs' _ K _ IH]; intros l.
  - apply (dc_refl _ _ _ C).
  - specialize (IH (l ++ [f])). rewrite <- !app_assoc in IH. exact IH.
  - eapply (dc_trans _ _ _ C); [exact (dc_drop _ _ _ C l n v fs K)|exact (IH l)].
  - eapply (dc_trans _ _ _ C); [exact (dc_cut _ _ _ C l n v w fs K)|]. specialize (IH (l ++ [(n, v)])). rewrite <- !app_assoc in IH. exact IH.
Qed.
Corollary drops_framing same dr cu lm fs fs' : DropContract same dr cu -> ClientDrops dr cu lm fs fs' -> forall n, In n protected_names -> field_values n fs' = field_values n fs.
Proof. intros C D n I. symmetry. exact (dc_protected _ _ _ C _ _ (drops_same _ _ _ _ _ _ C D) n I). Qed.
(** So the contract leaves no permission for a protected field. *)
Lemma protected_low : forall n, In n protected_names -> lower n = n.
Proof. apply Forall_forall. repeat constructor. Qed.
Theorem protected_kept same dr cu : DropContract same dr cu -> forall n, In n protected_names -> dr n = false /\ forall v w, w <> [] -> cu n v w = false.
Proof.
  intros C n I. pose proof (protected_low n I) as L. split; [destruct (dr n) eqn:E; [exfalso|reflexivity]|intros v w W; destruct (cu n v w) eqn:E; [exfalso|reflexivity]]; rewrite <- L in E.
  - pose proof (dc_protected _ _ _ C _ _ (dc_drop _ _ _ C [] n [] [] E) n I) as X. cbn [List.app] in X. rewrite fv_cons, L, (proj2 (bytes_eqb_eq n n) eq_refl) in X. discriminate X.
  - pose proof (dc_protected _ _ _ C _ _ (dc_cut _ _ _ C [] n v w [] E) n I) as X. cbn [List.app] in X. rewrite !fv_cons, L, (proj2 (bytes_eqb_eq n n) eq_refl) in X. cbn in X. injection X as X.
    apply W. apply (app_inv_head v). rewrite app_nil_r. exact X.
Qed.
(** A judgement that meets it: a client leaves out what it would ignore,
    the advisory fields and those it does not know (§5.1). *)
Definition ref_drop (d : defs) (n : bytes) : bool := negb (mem n protected_names) && (mem n advisory_names || negb (known d n)).
Definition ref_same (d : defs) (fs fs' : list field) : Prop := forall n, ref_drop d n = false -> field_values n fs = field_values n fs'.
Theorem ref_contract d : DropContract (ref_same d) (ref_drop d) (fun n _ _ => ref_drop d n).
Proof.
  split.
  - intros fs n _. reflexivity.
  - intros a b c X Y n N. rewrite (X n N). exact (Y n N).
  - intros fs fs' X n I. apply X. unfold ref_drop. rewrite (proj2 (mem_In _ _) I). reflexivity.
  - intros l1 n v l2 D k K. rewrite !fv_app, fv_cons. destruct (bytes_eqb (lower n) k) eqn:E; [apply bytes_eqb_eq in E; congruence|reflexivity].
  - intros l1 n v w l2 D k K. rewrite !fv_app, !fv_cons. destruct (bytes_eqb (lower n) k) eqn:E; [apply bytes_eqb_eq in E; congruence|reflexivity].
Qed.
(** A field of [std] in neither list is kept: Set-Cookie, whose definition
    is elsewhere, and Pragma, which has no meaning in a response. *)
Example ref_drops : forallb (fun n => known (std true) n) (meaning_names ++ advisory_names) = true /\ forallb (ref_drop (std true)) advisory_names = true /\
  ref_drop (std true) (B "retry-after") = false /\ ref_drop (std true) (B "set-cookie") = false /\ ref_drop (std true) (B "x-new") = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
(** A meaning for which a field may be missing but not cut: the shorter
    number is another number.  No contract about it lets one cut. *)
Example cut_is_not_drop (same : list field -> list field -> Prop) dr cu : DropContract same dr cu ->
  (forall fs fs', same fs fs' -> forall v, field_values (B "x-wait") fs' = [v] -> field_values (B "x-wait") fs = [v]) -> cu (B "x-wait") (B "12") (B "0") = false.
Proof.
  intros C H. destruct (cu _ _ _) eqn:E; [exfalso|reflexivity]. pose proof (H _ _ (dc_cut _ _ _ C [] (B "x-wait") (B "12") (B "0") [] E) (B "12") ltac:(vm_compute; reflexivity)) as X. vm_compute in X. discriminate X.
Qed.
(** §4.1: a URI of 8000 octets SHOULD be handled, by senders too.  This is
    asked of an implementation, not of a message. *)
Definition UriSupport (lv : level) (lm : limits) : Prop := lv = Should -> 8 * 1000 <= lm_uri lm.

(** ** URIs in fields (§4.2.4)

    The fields of RFC 9110 that hold a URI reference.  A sender writes no
    userinfo in an http or https one; a reference that takes its scheme
    from the context counts too. *)
Definition uri_fields : list bytes := [B "content-location"; B "location"; B "referer"].
Definition ref_clean (v : bytes) : bool :=
  let u := parse_ref v in
  match u_sch u with Some s => match scheme_of s with Some _ => false | None => true end | None => false end ||
  match u_auth u with Some a => match a_user (parse_auth a) with None => true | Some _ => false end | None => true end.
Definition CleanRefs (fs : list field) : Prop := forall n v, In n uri_fields -> In v (field_values n fs) -> ref_clean v = true.
(** Any URI that may be sent as a target may be sent in a field, and a
    reference with no authority always. *)
Theorem clean_uri u : HttpUri false u -> ref_clean (print_ref u) = true.
Proof.
  intros H. unfold ref_clean. rewrite (parse_print u (http_uwf _ _ H)). destruct (hu_auth _ _ H) as (a & A & _ & _ & U). rewrite A, (U eq_refl). apply orb_true_r.
Qed.
Example clean_refs : map ref_clean [B "/a@b"; B "?x"; B "http://h/a"; B "ftp://u@h/"; B "http://u:p@h/"; B "HTTPS://u@h/"; B "//u@h/a"] = [true; true; true; true; false; false; false].
Proof. vm_compute. reflexivity. Qed.

(** ** Connection options (§7.6.1)

    An option names a field for this connection; never one that is for
    every recipient of the content.  The list is the standard fields
    covered so far, on the representation and on caching; the definition
    of an extension field has to say whether it is one. *)
Definition content_wide : list bytes :=
  [B "age"; s_cache_control; B "content-encoding"; B "content-language"; B "content-location"; B "content-range"; s_content_type; s_date; B "etag"; B "expires";
   B "last-modified"; B "pragma"; B "vary"].
Definition OptScope (fs : list field) : Prop := forall o, In o (conn_options fs) -> ~ In o content_wide.
(** A proxy whose own options are none of these keeps the rule, whatever
    it received. *)
Theorem relay_scope lv px remade fs fs' : HopOk lv px remade fs fs' -> forallb (fun n => negb (px_own px n)) content_wide = true -> OptScope fs'.
Proof.
  intros (H & _) F o I J. rewrite forallb_forall in F. specialize (F o J). rewrite (H o I) in F. discriminate F.
Qed.
Example opt_scope : OptScope [(B "Connection", B "close, X-Hop")] /\ ~ OptScope [(B "Connection", B "Cache-Control")].
Proof.
  split.
  - intros o I J. vm_compute in I, J. repeat (destruct I as [<-|I]; [repeat (destruct J as [J|J]; [discriminate J|]); exact J|]). exact I.
  - intros H. apply (H s_cache_control); vm_compute; auto.
Qed.
