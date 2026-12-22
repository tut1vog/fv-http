(** * IV65: the header handlers on one request memory

    The VST contract of each handler speaks of the memory that the handler
    uses: its field of [headers_in], the elements of that field's list,
    and little more.  [HandLink], [HostLink] and [PrhLink] read the answer
    of a call off it, and put in that the other fields stay as they are
    (row N8i6 of docs/pc-evidence.tsv).  Here that part is proved.

    - [St r c lg ver h] is one memory predicate for the whole state that
      the handlers share: the 31 [ngx_table_elt_t *] fields of
      [r->headers_in], each with its list of elements and the bytes of
      their names and values; [connection_type]; the browser flags;
      [server]; [port]; [r->http_version]; [r->connection] and its log.
      It holds the model's state [h] (SpecHeadersIn.hst);
    - [state_spec]: the contract of a handler on this state.  Called with
      the field [f] and an element that holds the line [l], it answers as
      [SpecHeadersIn.call_fun] does: NGX_OK, and the memory is [St]
      of the new state; or NGX_ERROR, and the request is finalized;
    - [plain_state], [conn_state], [ua_state]: the contracts proved of
      [ngx_http_process_header_line], [ngx_http_process_connection] and
      [ngx_http_process_user_agent] imply it (VST's [funspec_sub]).  The
      fields that a contract does not mention are in its frame, so that
      they are unchanged is the frame rule, not an assumption.  The other
      three handlers are in StateMem2.v;
    - StateCs.v: the other two units' copies of the struct agree with
      this one on every field used here;
    - [offsets_ok]: the offsets of the 31 fields and of [connection_type]
      are those that the struct of the verified units has.

    The value of a line is the element's own: [valm] says that the
    element at [e_p] holds the bytes of [e_l] and, after the value, the
    NUL that the caller writes.  For User-Agent the contract asks that the
    value does not end in a space (IV-F11): it is a premise of
    [ua_state], and [IVNgxAgent.value_clean] proves it of every line
    that the header caller stores. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
Require Import VST.concurrency.ghosts.
From Stdlib Require Import List String.
From NginxFV Require SpecHeadersIn SpecConnType.
From NginxFV.Conn Require Import LibcGeneral HdrModel HdrDefs ngx_http_header_handlers.
From NginxFV.Conn Require ConnTypePure Verif_conn Verif_hl Verif_ua.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope logic.

Module S := NginxFV.SpecHeadersIn.

(** ** The fields *)

Local Open Scope string_scope.
Definition slot_names : list (string * ident) := [
  ("host", _host); ("connection", _connection); ("if_modified_since", _if_modified_since);
  ("if_unmodified_since", _if_unmodified_since); ("if_match", _if_match); ("if_none_match", _if_none_match);
  ("user_agent", _user_agent); ("referer", _referer); ("content_length", _content_length);
  ("content_range", _content_range); ("content_type", _content_type); ("range", _range); ("if_range", _if_range);
  ("transfer_encoding", _transfer_encoding); ("te", _te); ("expect", _expect); ("upgrade", _upgrade);
  ("accept_encoding", _accept_encoding); ("via", _via); ("authorization", _authorization);
  ("proxy_authorization", _proxy_authorization); ("keep_alive", _keep_alive); ("x_forwarded_for", _x_forwarded_for);
  ("x_real_ip", _x_real_ip); ("accept", _accept); ("accept_language", _accept_language); ("depth", _depth);
  ("destination", _destination); ("overwrite", _overwrite); ("date", _date); ("cookie", _cookie)].
Local Close Scope string_scope.

Definition slots31 : list string := map fst slot_names.
(** The offset of the field number [n] in [ngx_http_headers_in_t]. *)
Definition slot_at (n : nat) : Z := 64 + 8 * Z.of_nat n.

Theorem offsets_ok : map (fun x => nested_field_offset (Tstruct _ngx_http_headers_in_s noattr) (DOT (snd x))) slot_names =
  map slot_at (seq 0 31).
Proof. vm_compute. reflexivity. Qed.

Fixpoint index (f : string) (l : list string) : option nat :=
  match l with [] => None | g :: l' => if String.eqb f g then Some 0%nat else option_map Datatypes.S (index f l') end.
(** The offset in a row of [ngx_http_headers_in]: of its field, or 0. *)
Definition off_of (f : string) : Z := match index f slots31 with Some n => slot_at n | None => 0 end.

(** A handler is called with the field and the offset of a row of the
    table that names it. *)
Definition Row_at (hd : S.handler) (f : string) (off : Z) : Prop :=
  exists w, In w S.headers_in_table /\ S.r_handler w = hd /\ S.r_slot w = f /\ off = off_of f.

Lemma index_nth f l n : index f l = Some n -> nth_error l n = Some f.
Proof.
  revert n. induction l as [|g l IH]; intros n H; [discriminate H|]. cbn [index] in H. destruct (String.eqb_spec f g) as [->|N].
  - injection H as <-. reflexivity.
  - destruct (index f l) as [k|]; [|discriminate H]. injection H as <-. exact (IH k eq_refl).
Qed.

(** Every row but Proxy-Connection's has one of the 31 fields. *)
Lemma rows_in_slots : forallb (fun w => match S.r_handler w with S.PProxyConnection => String.eqb (S.r_slot w) "0"
    | S.PHost => String.eqb (S.r_slot w) "host" | _ => match index (S.r_slot w) slots31 with Some _ => true | None => false end end)
  S.headers_in_table = true.
Proof. vm_compute. reflexivity. Qed.

Lemma row_slot hd f off : Row_at hd f off -> hd <> S.PProxyConnection -> exists n, nth_error slots31 n = Some f /\ off = slot_at n.
Proof.
  intros (w & I & H & <- & ->) N. pose proof (proj1 (forallb_forall _ _) rows_in_slots w I) as R. cbv beta in R.
  unfold off_of. destruct (index (S.r_slot w) slots31) as [n|] eqn:E; [exists n; split; [exact (index_nth _ _ _ E)|reflexivity]|].
  exfalso. rewrite H in R. destruct hd; try discriminate R; [|exact (N eq_refl)].
  apply String.eqb_eq in R. rewrite R in E. discriminate E.
Qed.

Lemma row_host f off : Row_at S.PHost f off -> f = "host"%string.
Proof.
  intros (w & I & H & <- & _). pose proof (proj1 (forallb_forall _ _) rows_in_slots w I) as R. cbv beta in R.
  rewrite H in R. exact (proj1 (String.eqb_eq _ _) R).
Qed.

(** ** Elements *)

(** An element: its address, [hash], where its name and value are, and
    the line it holds. *)
Record elt := EE { e_p : val; e_h : val; e_kd : val; e_vd : val; e_l : S.line }.
Definition kb (e : elt) : list byte := map Byte.repr (fst (e_l e)).
Definition vb (e : elt) : list byte := map Byte.repr (snd (e_l e)).

Definition is_byte (z : Z) : Prop := 0 <= z <= Byte.max_unsigned.
Definition eok (e : elt) : Prop :=
  field_compatible telt [] (e_p e) /\ Forall is_byte (fst (e_l e)) /\ Forall is_byte (snd (e_l e)).

(** The value: its length and address in the element, its bytes and the
    NUL after them. *)
Definition valm (e : elt) : mpred :=
  field_at Tsh telt (DOT _value) (vl (Zlength (vb e)), e_vd e) (e_p e) *
  data_at Tsh (tarray tuchar (Zlength (vb e) + 1)) (map Vubyte (vb e ++ [Byte.zero])) (e_vd e).
Definition keym (e : elt) : mpred := vrep (key_vs Tsh (e_p e) (e_kd e) (kb e)).
Definition body (e : elt) : mpred := keym e * valm e.
Definition bodies (es : list elt) : mpred := iter_sepcon body es.
Definition hpairs (es : list elt) : list (val * val) := map (fun e => (e_p e, e_h e)) es.

(** One field: the list that starts in it, and its elements. *)
Definition field_mem (r : val) (n : nat) (es : list elt) : mpred :=
  cells (slot r (slot_at n)) (map e_p es) * hashes (hpairs es) * bodies es.

(** The element the caller has just filled in: not in a list yet. *)
Definition new_elt (e : elt) : mpred :=
  data_at_ Tsh (tptr telt) (nx (e_p e)) * field_at Tsh telt (DOT _hash) (e_h e) (e_p e) * body e.

(** ** The shared state *)

Definition all_fields (r : val) (m : nat -> list elt) : mpred := iter_sepcon (fun n => field_mem r n (m n)) (seq 0 31).
Definition other_fields (r : val) (n : nat) (m : nat -> list elt) : mpred :=
  iter_sepcon (fun j => field_mem r j (m j)) (filter (fun j => negb (Nat.eqb j n)) (seq 0 31)).

Definition Holds (m : nat -> list elt) (h : S.hst) : Prop :=
  (forall n f, nth_error slots31 n = Some f -> S.slots h f = map e_l (m n)) /\
  (forall n, Forall eok (m n)) /\ 0 <= S.ctype h <= 2.

(** [r->pool]: only ngx_http_process_host reads it. *)
Definition pool_mem (r : val) : mpred := EX pl : val, !!is_pointer_or_null pl && field_at Tsh treq (DOT _pool) pl r.

Definition rest (r c lg : val) (ver : Z) (F : fl) (sl : Z) (sd pv : val) : mpred :=
  field_at Tsh treq (DOT _http_version) (vl ver) r * field_at Tsh treq (DOT _connection) c r *
  field_at Tsh tconn (DOT _log) lg c * field_at Tsh treq (DOT _headers_in DOT _server) (vl sl, sd) r *
  field_at Tsh treq (DOT _port) pv r * pool_mem r * flags_rep r F.

Definition St (r c lg : val) (ver : Z) (h : S.hst) : mpred :=
  EX m : nat -> list elt, EX F : fl, EX sl : Z, EX sd : val, EX pv : val,
    !!(Holds m h /\ field_compatible treq [] r /\ 0 <= sl <= Int64.max_unsigned) &&
    (all_fields r m * field_at Tsh treq (DOT _headers_in DOT _connection_type) (vi (S.ctype h)) r * rest r c lg ver F sl sd pv).

(** *** One field in focus *)

Definition upd (m : nat -> list elt) (n : nat) (es : list elt) : nat -> list elt := fun j => if Nat.eqb j n then es else m j.

Lemma seq_split n k : (n < k)%nat -> Permutation (seq 0 k) (n :: filter (fun j => negb (Nat.eqb j n)) (seq 0 k)).
Proof.
  intros H. apply NoDup_Permutation; [apply seq_NoDup| |].
  - constructor; [|apply NoDup_filter, seq_NoDup]. intros I. apply filter_In in I as [_ I]. rewrite Nat.eqb_refl in I. discriminate I.
  - intros j. cbn [In]. rewrite filter_In, negb_true_iff, Nat.eqb_neq, in_seq. split; [|intros [<-|[I _]]; lia].
    intros I. destruct (Nat.eq_dec n j); [left; assumption|right; split; [lia|congruence]].
Qed.

Lemma focus_gen (Q : nat -> mpred) n k : (n < k)%nat ->
  iter_sepcon Q (seq 0 k) = Q n * iter_sepcon Q (filter (fun j => negb (Nat.eqb j n)) (seq 0 k)).
Proof. intros H. rewrite (iter_sepcon_permutation _ (seq_split n k H)). reflexivity. Qed.

Lemma focus r m n : (n < 31)%nat -> all_fields r m = field_mem r n (m n) * other_fields r n m.
Proof. exact (focus_gen (fun j => field_mem r j (m j)) n 31). Qed.

Lemma others_gen (Q Q' : nat -> mpred) n l : (forall j, j <> n -> Q j = Q' j) ->
  iter_sepcon Q (filter (fun j => negb (Nat.eqb j n)) l) = iter_sepcon Q' (filter (fun j => negb (Nat.eqb j n)) l).
Proof.
  intros H. apply iter_sepcon_func_strong. intros j I. apply filter_In in I as [_ I]. apply H.
  intros ->. rewrite Nat.eqb_refl in I. discriminate I.
Qed.

Lemma others r m n es : other_fields r n (upd m n es) = other_fields r n m.
Proof.
  apply others_gen. intros j N. unfold upd. destruct (Nat.eqb_spec j n); [contradiction|reflexivity].
Qed.

Lemma refocus r m n es : (n < 31)%nat -> all_fields r (upd m n es) = field_mem r n es * other_fields r n m.
Proof. intros H. rewrite (focus r _ n H), others. unfold upd. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma slot_lt n f : nth_error slots31 n = Some f -> (n < 31)%nat.
Proof. intros H. apply (nth_error_Some slots31 n). congruence. Qed.

Lemma slots_nodup : NoDup slots31.
Proof. repeat (constructor; [cbn; intuition discriminate|]). constructor. Qed.

(** The state after the list of one field has changed. *)
Lemma holds_upd m h n f es ls ct g : Holds m h -> nth_error slots31 n = Some f -> Forall eok es -> ls = map e_l es -> 0 <= ct <= 2 ->
  Holds (upd m n es) (S.mkHst (S.set_slot h f ls) ct g).
Proof.
  intros (A & B & C) Hn E -> R. split; [|split; [|exact R]].
  - intros j f' Hj. cbn [S.slots]. unfold S.set_slot, upd. destruct (Nat.eqb_spec j n) as [->|N].
    + assert (f' = f) by congruence. subst f'. rewrite String.eqb_refl. reflexivity.
    + destruct (String.eqb_spec f' f) as [->|N']; [|exact (A j f' Hj)]. exfalso. apply N.
      apply (proj1 (NoDup_nth_error slots31) slots_nodup j n (slot_lt _ _ Hj)). congruence.
  - intros j. unfold upd. destruct (Nat.eqb j n); [exact E|exact (B j)].
Qed.

Lemma holds_same m h ct g : Holds m h -> 0 <= ct <= 2 -> Holds m (S.mkHst (S.slots h) ct g).
Proof. intros (A & B & _) R. split; [exact A|]. split; [exact B|exact R]. Qed.

(** ** The contract on the shared state *)

(** The element that a call has not put in a list: Proxy-Connection's
    (it is only in the list of all headers). *)
Definition left_over (hd : S.handler) (e : elt) : mpred := match hd with S.PProxyConnection => new_elt e | _ => emp end.

(** The handler [hd], in the C function [id].  [ok l]: what it asks of
    the line besides being one; [Lt gv]: the read-only literals of the
    unit.  What it does is [SpecHeadersIn.call_fun]: one function of the
    whole state. *)
Definition state_spec (id : ident) (hd : S.handler) (ok : S.line -> Prop) (Lt : globals -> mpred) : ident * funspec :=
 DECLARE id
  WITH r : val, c : val, lg : val, ver : Z, h : S.hst, e : elt, fo : string * Z, l : list Z, g : gname, gv : globals
  PRE [ tptr treq, tptr telt, tulong ]
    PROP (Row_at hd (fst fo) (snd fo); eok e; ok (e_l e); 0 <= ver <= Int64.max_unsigned; is_pointer_or_null lg)
    PARAMS (r; e_p e; vl (snd fo)) GLOBALS (gv)
    SEP (St r c lg ver h; new_elt e; ghost_var gsh1 l g; Lt gv)
  POST [ tlong ]
    PROP () RETURN (vl (match S.call_fun ver hd (fst fo) (e_l e) h with Some _ => 0 | None => -1 end))
    SEP (match S.call_fun ver hd (fst fo) (e_l e) h with
         | Some h' => St r c lg ver h' * left_over hd e * ghost_var gsh1 l g
         | None => TT
         end; Lt gv).

(** ** Bytes *)

Lemma vb_ub e : eok e -> map Byte.unsigned (vb e) = snd (e_l e).
Proof.
  intros (_ & _ & H). unfold vb. rewrite map_map. induction H as [|z v Hz _ IH]; [reflexivity|].
  cbn [map]. rewrite IH. f_equal. apply Byte.unsigned_repr. exact Hz.
Qed.

Lemma slot_range n : (n < 31)%nat -> 0 <= slot_at n <= Int64.max_unsigned.
Proof. intros H. unfold slot_at. rep_lia. Qed.

Lemma hpairs_fst es : map fst (hpairs es) = map e_p es.
Proof. unfold hpairs. rewrite map_map. reflexivity. Qed.
Lemma hpairs_ok es : Forall eok es -> Forall (fun e => field_compatible telt [] (fst e)) (hpairs es).
Proof. intros H. unfold hpairs. apply Forall_map. eapply Forall_impl; [|exact H]. intros e (A & _). exact A. Qed.

Lemma hashes_snoc es e : hashes (hpairs (es ++ [e])) = hashes (hpairs es) * field_at Tsh telt (DOT _hash) (e_h e) (e_p e).
Proof.
  unfold hashes, hpairs. rewrite !map_app, fold_right_app. cbn [map fold_right fst snd].
  rewrite sepcon_emp. induction es as [|a es IH]; cbn [map fold_right]; [rewrite emp_sepcon; reflexivity|].
  rewrite IH, sepcon_assoc. reflexivity.
Qed.

Lemma bodies_snoc es e : bodies (es ++ [e]) = bodies es * body e.
Proof. unfold bodies. rewrite iter_sepcon_app. cbn [iter_sepcon]. rewrite sepcon_emp. reflexivity. Qed.

(** The new element at the end of the field's list. *)
Lemma field_snoc r n es e :
  field_mem r n (es ++ [e]) =
  cells (slot r (slot_at n)) (map fst (hpairs es) ++ [e_p e]) * hashes (hpairs es) * bodies es *
    (field_at Tsh telt (DOT _hash) (e_h e) (e_p e) * body e).
Proof.
  unfold field_mem. rewrite hashes_snoc, bodies_snoc, map_app, hpairs_fst. cbn [map].
  apply pred_ext; cancel.
Qed.

(** Appending the element to the field of a held state. *)
Lemma holds_push m h n f e ct : Holds m h -> nth_error slots31 n = Some f -> eok e -> 0 <= ct <= 2 ->
  Holds (upd m n (m n ++ [e])) (S.mkHst (S.set_slot h f (S.slots h f ++ [e_l e])) ct (S.hist h)).
Proof.
  intros I Hn E R. apply (holds_upd m h n f); auto.
  - apply Forall_app. split; [apply I|repeat constructor; exact E || apply E].
  - rewrite map_app, (proj1 I n f Hn). reflexivity.
Qed.

(** ** ngx_http_process_header_line *)

Definition no_lits (_ : globals) : mpred := emp.

(** The start of each proof below: the arguments, the premises and the
    state opened at the field that is called. *)
Ltac state_intro r c lg ver h e n f l g' gv' off w m F sl sd pv Hn He Ho Hv Hl Ln Rn Hm Fr Rs :=
  do_funspec_sub; destruct w as [[[[[[[[[r c] lg] ver] h] e] [f off]] l] g'] gv']; cbn [fst snd S.call_fun left_over] in *;
  apply derives_extract_prop; intros (Hn & He & Ho & Hv & Hl & _);
  destruct (row_slot _ _ _ Hn ltac:(discriminate)) as (n & Hn' & ->); clear Hn; rename Hn' into Hn;
  pose proof (slot_lt n f Hn) as Ln; pose proof (slot_range n Ln) as Rn;
  unfold St at 1; Intros m F sl sd pv;
  match goal with X : Holds m h |- _ => rename X into Hm end;
  match goal with X : field_compatible treq [] r |- _ => rename X into Fr end;
  match goal with X : 0 <= sl <= _ |- _ => rename X into Rs end;
  rewrite (focus r m n Ln).

(** The two halves of [funspec_sub] at the arguments and the frame
    given: the precondition, and what the postcondition gives back. *)
Ltac sub_split tac :=
  apply andp_right;
  [rewrite TT_andp; rewrite prop_true_andp by tac; rewrite prop_true_andp by assumption
  |apply prop_right; let rho := fresh "rho" in intros rho; apply andp_left2; rewrite !TT_andp].
Lemma ret_frame (P : Prop) (Fm Q A B : mpred) : (P -> Fm * Q |-- B) -> Fm * (!! P && Q) |-- !! P && B.
Proof. intros H. rewrite sepcon_andp_prop. apply derives_extract_prop. intros X. apply andp_right; [apply prop_right; exact X|exact (H X)]. Qed.

Theorem plain_state : funspec_sub (snd ngx_http_process_header_line_spec)
  (snd (state_spec _ngx_http_process_header_line S.PLine (fun _ => True) no_lits)).
Proof.
  state_intro r c lg ver h e n f l g' gv' off w m F sl sd pv Hn He Ho Hv Hl Ln Rn Hm Fr Rs.
  Exists (r, e_p e, slot_at n, hpairs (m n))
    (bodies (m n) * other_fields r n m * field_at Tsh treq (DOT _headers_in DOT _connection_type) (vi (S.ctype h)) r *
     rest r c lg ver F sl sd pv * field_at Tsh telt (DOT _hash) (e_h e) (e_p e) * body e * ghost_var gsh1 l g').
  sub_split ltac:(split; [exact Fr|split; [apply He|split; [apply hpairs_ok, Hm|split; [exact Rn|exact I]]]]).
  - rewrite hpairs_fst. unfold field_mem, new_elt, no_lits. cancel.
  - apply (ret_frame _ _ _ emp). intros _. unfold St. Exists (upd m n (m n ++ [e])) F sl sd pv.
    rewrite prop_true_andp by (split; [exact (holds_push m h n f e _ Hm Hn He (proj2 (proj2 Hm)))|split; assumption]).
    rewrite (refocus r m n _ Ln), field_snoc. unfold no_lits. cancel.
Qed.

(** ** ngx_http_process_connection *)

Lemma value_split a b p : field_at Tsh telt (DOT _value) (a, b) p =
  field_at Tsh telt (DOT _value DOT _len) a p * field_at Tsh telt (DOT _value DOT _data) b p.
Proof.
  unfold_field_at 1%nat. reflexivity.
Qed.

Lemma vbz_len e : Zlength (vb e ++ [Byte.zero]) = Zlength (vb e) + 1.
Proof. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. Qed.

Lemma conn_type_range v k : NginxFV.SpecConnType.conn_type v = Some k -> 0 <= k <= 2.
Proof.
  unfold NginxFV.SpecConnType.conn_type. destruct (NginxFV.SpecConnType.has_ci _ _); [injection 1 as <-; lia|].
  destruct (NginxFV.SpecConnType.has_ci _ _); [injection 1 as <-; lia|discriminate].
Qed.

Definition ctype_of (l : S.line) (n : Z) : Z :=
  match NginxFV.SpecConnType.conn_type (snd l ++ [0]) with Some k => k | None => n end.

Lemma ctype_after e n : eok e -> conn_type (vb e ++ [Byte.zero]) (vi n) = vi (ctype_of (e_l e) n).
Proof.
  intros E. rewrite NginxFV.Conn.ConnTypePure.conn_type_pure. unfold ctype_of. rewrite map_app.
  change (map NginxFV.Conn.LibcGeneral.ub (vb e)) with (map Byte.unsigned (vb e)). rewrite (vb_ub e E).
  change (map NginxFV.Conn.LibcGeneral.ub [Byte.zero]) with [0].
  destruct (NginxFV.SpecConnType.conn_type _); reflexivity.
Qed.

Definition conn_lits (gv : globals) : mpred := lit gv ___stringlit_2 s_close * lit gv ___stringlit_3 s_keep_alive.

Theorem conn_state : funspec_sub (snd ngx_http_process_connection_spec)
  (snd (state_spec _ngx_http_process_connection S.PConnection (fun _ => True) conn_lits)).
Proof.
  state_intro r c lg ver h e n f l g' gv' off w m F sl sd pv Hn He Ho Hv Hl Ln Rn Hm Fr Rs.
  Exists (r, e_p e, slot_at n, hpairs (m n), Tsh, e_vd e, vb e ++ [Byte.zero], vi (S.ctype h), gv')
    (bodies (m n) * other_fields r n m * rest r c lg ver F sl sd pv * field_at Tsh telt (DOT _hash) (e_h e) (e_p e) *
     keym e * field_at Tsh telt (DOT _value DOT _len) (vl (Zlength (vb e))) (e_p e) * ghost_var gsh1 l g').
  apply andp_right; [|apply prop_right; intros rho; apply andp_left2; rewrite !TT_andp].
  - rewrite prop_true_andp by (split; [apply He|split; [apply hpairs_ok, Hm|split; [exact Rn|split; [auto|split; [apply in_or_app; right; left; reflexivity|exact I]]]]]).
    rewrite prop_true_andp by assumption. rewrite prop_true_andp by (split; [assumption|exact I]).
    rewrite hpairs_fst, vbz_len. unfold field_mem, new_elt, body, valm, conn_lits. rewrite value_split. cancel.
  - apply (ret_frame _ _ _ emp). intros _. unfold St. Exists (upd m n (m n ++ [e])) F sl sd pv.
    rewrite prop_true_andp by (split; [apply (holds_push m h n f e (ctype_of (e_l e) (S.ctype h)) Hm Hn He)|split; assumption];
      unfold ctype_of; destruct (NginxFV.SpecConnType.conn_type _) eqn:E; [exact (conn_type_range _ _ E)|apply Hm]).
    rewrite (refocus r m n _ Ln), field_snoc, (ctype_after e _ He), vbz_len. unfold conn_lits, body, valm. rewrite value_split. cbn [S.ctype S.call_connection].
    fold (ctype_of (e_l e) (S.ctype h)). cancel.
Qed.

(** ** ngx_http_process_user_agent *)

(** What the contract asks of the value: it does not end in a space. *)
Definition trimmed (l : S.line) : Prop := last (snd l) 0 <> 32.

Lemma trimmed_vb e : eok e -> trimmed (e_l e) -> 0 < Zlength (vb e) -> Znth (Zlength (vb e) - 1) (vb e ++ [Byte.zero]) <> Byte.repr 32.
Proof.
  intros (_ & _ & B) T L. rewrite app_Znth1 by lia. unfold trimmed in T. unfold vb in *.
  destruct (snd (e_l e)) as [|z v _] using rev_ind; [rewrite Zlength_nil in L; lia|]. rewrite last_last in T.
  rewrite map_app. cbn [map]. rewrite Zlength_app, Zlength_cons, Zlength_nil, app_Znth2 by lia.
  replace (_ - _) with 0 by lia. rewrite Znth_0_cons. intros X. apply T.
  apply Forall_app in B as [_ B]. inversion B as [|? ? Bz _]; subst. unfold is_byte in Bz.
  apply (f_equal Byte.unsigned) in X. rewrite !Byte.unsigned_repr in X by rep_lia. exact X.
Qed.

Theorem ua_state : funspec_sub (snd ngx_http_process_user_agent_spec)
  (snd (state_spec _ngx_http_process_user_agent S.PUserAgent trimmed ua_lits)).
Proof.
  state_intro r c lg ver h e n f l g' gv' off w m F sl sd pv Hn He Ho Hv Hl Ln Rn Hm Fr Rs.
  Exists (r, e_p e, slot_at n, hpairs (m n), Tsh, e_vd e, Zlength (vb e), vb e ++ [Byte.zero], F, gv')
    (bodies (m n) * other_fields r n m * field_at Tsh treq (DOT _headers_in DOT _connection_type) (vi (S.ctype h)) r *
     (field_at Tsh treq (DOT _http_version) (vl ver) r * field_at Tsh treq (DOT _connection) c r *
      field_at Tsh tconn (DOT _log) lg c * field_at Tsh treq (DOT _headers_in DOT _server) (vl sl, sd) r * field_at Tsh treq (DOT _port) pv r * pool_mem r) *
     field_at Tsh telt (DOT _hash) (e_h e) (e_p e) * keym e * ghost_var gsh1 l g').
  apply andp_right; [|apply prop_right; intros rho; apply andp_left2; rewrite !TT_andp].
  - rewrite prop_true_andp.
    2:{ split; [apply He|]. split; [apply hpairs_ok, Hm|]. split; [exact Rn|]. split; [auto|]. split; [apply Zlength_nonneg|].
        split; [apply vbz_len|]. split; [rewrite app_Znth2, Z.sub_diag by lia; reflexivity|]. split; [exact (trimmed_vb e He Ho)|exact I]. }
    rewrite prop_true_andp by assumption. rewrite prop_true_andp by (split; [assumption|exact I]).
    rewrite hpairs_fst. unfold field_mem, new_elt, body, valm, rest. cancel.
  - apply (ret_frame _ _ _ emp). intros _. unfold St. Exists (upd m n (m n ++ [e])) (ua_flags (vb e ++ [Byte.zero]) (Zlength (vb e)) F) sl sd pv.
    rewrite prop_true_andp by (split; [exact (holds_push m h n f e _ Hm Hn He (proj2 (proj2 Hm)))|split; assumption]).
    rewrite (refocus r m n _ Ln), field_snoc. unfold body, valm, rest. cancel.
Qed.

(** ** The verified functions meet these contracts *)

Definition no_rest (_ : unit) : mpred := emp.

Theorem plain_state_body : semax_body Vprog (Gprog no_rest) f_ngx_http_process_header_line
  (state_spec _ngx_http_process_header_line S.PLine (fun _ => True) no_lits).
Proof. eapply semax_body_funspec_sub; [apply Verif_hl.body_ngx_http_process_header_line|exact plain_state|]. apply compute_list_norepet_e; reflexivity. Qed.
Theorem conn_state_body : semax_body Vprog (Gprog no_rest) f_ngx_http_process_connection
  (state_spec _ngx_http_process_connection S.PConnection (fun _ => True) conn_lits).
Proof. eapply semax_body_funspec_sub; [apply Verif_conn.body_ngx_http_process_connection|exact conn_state|]. apply compute_list_norepet_e; reflexivity. Qed.
Theorem ua_state_body : semax_body Vprog (Gprog no_rest) f_ngx_http_process_user_agent
  (state_spec _ngx_http_process_user_agent S.PUserAgent trimmed ua_lits).
Proof. eapply semax_body_funspec_sub; [apply Verif_ua.body_ngx_http_process_user_agent|exact ua_state|]. apply compute_list_norepet_e; reflexivity. Qed.
