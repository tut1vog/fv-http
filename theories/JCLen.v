(** * CO-10 (file JCLen): a length-field reader that knows no implementation

    A T1 reader description ([JCComp.rdesc]) written from RFC 9112 alone:
    the head is the lines up to the first empty one (§2.1), and without
    Transfer-Encoding the message ends [Content-Length] bytes after the
    head, or with the head if there is no such field (§6.3, rules 6 and 7;
    a request).  The reader closes after a message whose Connection field
    is "close" (RFC 9112 §9.6).  It declines everything else: a message
    with Transfer-Encoding, two Content-Length fields, or a length that is
    not all digits.

    - [len_valid]: a valid description.
    - [Normal]: a class of ordinary requests, by the bytes they are made
      of: an upper-case method other than CONNECT and TRACE, an origin-form
      target, letters, digits and "-" in field names, printable values, one
      well-formed Host, no Transfer-Encoding, and a Content-Length that is
      the length of the body.
    - [len_normal]: on a normal request followed by any bytes, the reader
      ends where the request ends.
    - [stream_run]: any description that does so on every request of a
      stream has the run [cuts] on the stream.

    This file imports no model of an implementation; that nginx's model
    agrees on the class is [JCLenNgx].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes JCComp.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The reader *)
Definition str (s : String.string) : bytes := String.list_byte_of_string s.

(** The lines before the first empty line, and what follows it. *)
Fixpoint head (acc : bytes) (ls : list bytes) (x : bytes) : option (list bytes * bytes) :=
  match x with
  | b :: x1 =>
      match x1 with
      | c :: x2 =>
          if byte_eqb b CR && byte_eqb c LF
          then match acc with [] => Some (rev ls, x2) | _ => head [] (rev acc :: ls) x2 end
          else head (b :: acc) ls x1
      | [] => None
      end
  | [] => None
  end.

Fixpoint lws (v : bytes) : bytes :=
  match v with b :: v' => if byte_eqb b SP || byte_eqb b HTAB then lws v' else v | [] => [] end.
Definition ows (v : bytes) : bytes := rev (lws (rev (lws v))).

(** The value of a field line whose name, in lower case, is [k]. *)
Fixpoint fval (k l : bytes) : option bytes :=
  match k, l with
  | [], b :: l' => if byte_eqb b COLON then Some (ows l') else None
  | a :: k', b :: l' => if byte_eqb a (lower_byte b) then fval k' l' else None
  | _, [] => None
  end.
Definition vals (k : bytes) (ls : list bytes) : list bytes :=
  flat_map (fun l => match fval k l with Some v => [v] | None => [] end) ls.

Definition dig (b : byte) : bool := (48 <=? bnat b) && (bnat b <=? 57).
Definition is_close (v : bytes) : bool := bytes_eqb (lower v) (str "close").

(** After a head of [h] bytes whose field lines are [ls], with [r] still
    unread: where the message ends. *)
Definition len_body (h : nat) (ls : list bytes) (r : bytes) : option (nat * nat * bool) :=
  let k := existsb is_close (vals (str "connection") ls) in
  match vals (str "transfer-encoding") ls, vals (str "content-length") ls with
  | [], [] => Some (h, h, k)
  | [], [v] => let n := decimal_value v in
               if negb (bytes_eqb v []) && forallb dig v && (n <=? length r) then Some (h + n, h + n, k) else None
  | _, _ => None
  end.

Definition len_read : rdesc := fun x =>
  match head [] [] x with
  | Some (_ :: ls, r) => len_body (length x - length r) ls r
  | _ => None
  end.

Lemma len_body_le h ls r m c k : len_body h ls r = Some (m, c, k) -> h <= m /\ m = c /\ m <= h + length r.
Proof.
  unfold len_body. destruct (vals (str "transfer-encoding") ls); [|discriminate].
  destruct (vals (str "content-length") ls) as [|v [|? ?]]; [|destruct (_ && _) eqn:B|]; try discriminate.
  - intros H. injection H as <- <- _. lia.
  - intros H. injection H as <- <- _. apply andb_true_iff in B as [_ B]. apply Nat.leb_le in B. lia.
Qed.

Lemma head_shrinks : forall n x acc ls hs r, length x <= n -> head acc ls x = Some (hs, r) -> length r < length x.
Proof.
  induction n as [|n IH]; intros [|b [|c x]] acc ls hs r L H; cbn in L; try discriminate; try lia.
  cbn [head] in H. destruct (byte_eqb b CR && byte_eqb c LF).
  - destruct acc; [injection H as _ <-; cbn; lia|]. apply IH in H; cbn; lia.
  - apply (IH (c :: x) (b :: acc) ls) in H; cbn in *; lia.
Qed.

Theorem len_valid : Valid len_read.
Proof.
  intros s m c k H. unfold len_read in H. destruct (head [] [] s) as [[[|l ls] r]|] eqn:E; try discriminate.
  apply (head_shrinks _ _ _ _ _ _ (le_n _)) in E. apply len_body_le in H. lia.
Qed.

(** ** Normal requests *)
Record nreq := { q_m : bytes; q_t : bytes; q_fs : list (bytes * bytes); q_body : bytes }.

Definition crlf : bytes := [CR; LF].
Definition q_rl (q : nreq) : bytes := q_m q ++ [SP] ++ q_t q ++ [SP] ++ str "HTTP/1.1".
Definition f_line (f : bytes * bytes) : bytes := fst f ++ [COLON; SP] ++ snd f.
Definition f_lines (fs : list (bytes * bytes)) : bytes := concat (map (fun f => f_line f ++ crlf) fs).
Definition q_head (q : nreq) : bytes := q_rl q ++ crlf ++ f_lines (q_fs q) ++ crlf.
Definition q_bytes (q : nreq) : bytes := q_head q ++ q_body q.

Definition named (k : bytes) (f : bytes * bytes) : bool := bytes_eqb (lower (fst f)) k.
Definition fvals (k : bytes) (fs : list (bytes * bytes)) : list bytes := map snd (filter (named k) fs).
Definition q_close (q : nreq) : bool := existsb is_close (fvals (str "connection") (q_fs q)).

Definition upper (b : byte) : bool := (65 <=? bnat b) && (bnat b <=? 90).
Definition alnum (b : byte) : bool := dig b || upper b || (97 <=? bnat b) && (bnat b <=? 122).
Definition nchar (b : byte) : bool := alnum b || byte_eqb b x2d.
Definition visible (b : byte) : bool := (33 <=? bnat b) && (bnat b <=? 126).
Definition vchar (b : byte) : bool := visible b || byte_eqb b SP || byte_eqb b HTAB.
Definition All (P : byte -> bool) (u : bytes) : Prop := Forall (fun b => P b = true) u.

(** A host: labels of letters, digits and "-", separated by single dots,
    and at most four digits of port. *)
Definition HostOk (v : bytes) : Prop := exists l ls po,
  v = l ++ concat (map (fun l => x2e :: l) ls) ++ po /\
  Forall (fun l => l <> [] /\ All nchar l) (l :: ls) /\
  (po = [] \/ exists ds, po = x3a :: ds /\ All dig ds /\ length ds <= 4).

(** Fields a request carries at most once. *)
Definition singles : list bytes := map str
  ["host"; "content-length"; "transfer-encoding"; "connection"; "expect"; "authorization"; "proxy-authorization";
   "if-match"; "if-none-match"; "if-modified-since"; "if-unmodified-since"; "if-range"; "content-range"].

Record Normal (q : nreq) : Prop := {
  n_method : q_m q <> [] /\ All upper (q_m q) /\ q_m q <> str "CONNECT" /\ q_m q <> str "TRACE";
  n_target : exists u, q_t q = x2f :: u /\ All visible u;
  n_names : Forall (fun f => fst f <> [] /\ All nchar (fst f)) (q_fs q);
  n_values : Forall (fun f => All vchar (snd f) /\ visible (hd x61 (snd f)) = true /\ visible (last (snd f) x61) = true) (q_fs q);
  n_single : forall k, In k singles -> length (fvals k (q_fs q)) <= 1;
  n_host : exists v, fvals (str "host") (q_fs q) = [v] /\ HostOk v;
  n_te : fvals (str "transfer-encoding") (q_fs q) = [];
  n_length : match fvals (str "content-length") (q_fs q) with
             | [] => q_body q = []
             | v :: _ => v <> [] /\ All dig v /\ decimal_value v = length (q_body q)
             end;
  n_conn : Forall (fun v => lower v = str "close" \/ lower v = str "keep-alive") (fvals (str "connection") (q_fs q));
  n_size : (N.of_nat (length (q_body q)) < 2 ^ 63)%N }.

(** ** The reader on a normal request *)
Lemma bf_nchar b : nchar b = true -> byte_eqb b COLON = false /\ byte_eqb b CR = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H|split; reflexivity]. Qed.
Lemma bf_vchar b : vchar b = true -> byte_eqb b CR = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H|reflexivity]. Qed.
Lemma bf_visible b : visible b = true -> byte_eqb b SP || byte_eqb b HTAB = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H|reflexivity]. Qed.
Lemma bf_vis_vchar b : visible b = true -> vchar b = true.
Proof. unfold vchar. intros ->. reflexivity. Qed.
Lemma bf_up_vchar b : upper b = true -> vchar b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H|reflexivity]. Qed.
Lemma bf_lower_colon b : byte_eqb b COLON = false -> forall a, a = lower_byte b -> byte_eqb a COLON = false.
Proof. intros H a ->. destruct b; vm_compute in H |- *; first [discriminate H|reflexivity]. Qed.

Lemma All_impl (P Q : byte -> bool) u : (forall b, P b = true -> Q b = true) -> All P u -> All Q u.
Proof. intros H. apply Forall_impl. exact H. Qed.

Lemma head_line l : forall acc ls x, Forall (fun b => byte_eqb b CR = false) l -> rev acc ++ l <> [] ->
  head acc ls (l ++ crlf ++ x) = head [] ((rev acc ++ l) :: ls) x.
Proof.
  induction l as [|b l IH]; intros acc ls x H N.
  - rewrite app_nil_r in *. cbn. destruct acc; [contradiction N; reflexivity|reflexivity].
  - inversion H as [|? ? Hb Hl]; subst.
    assert (E : head acc ls ((b :: l) ++ crlf ++ x) = head (b :: acc) ls (l ++ crlf ++ x)).
    { destruct l; cbn [app head crlf]; rewrite Hb; reflexivity. }
    rewrite E, IH; [cbn [rev]; rewrite <- app_assoc; reflexivity|exact Hl|]. cbn [rev]. rewrite <- app_assoc. destruct (rev acc); discriminate.
Qed.

Definition FieldsOk (fs : list (bytes * bytes)) : Prop :=
  Forall (fun f => fst f <> [] /\ All nchar (fst f)) fs /\
  Forall (fun f => All vchar (snd f) /\ visible (hd x61 (snd f)) = true /\ visible (last (snd f) x61) = true) fs.

Lemma head_fields : forall fs ls x, FieldsOk fs ->
  head [] ls (f_lines fs ++ crlf ++ x) = Some (rev ls ++ map f_line fs, x).
Proof.
  induction fs as [|f fs IH]; intros ls x (Hn & Hv).
  - cbn. rewrite app_nil_r. reflexivity.
  - inversion Hn as [|? ? (N & Hn1) Hn']; subst. inversion Hv as [|? ? (Hv1 & _) Hv']; subst.
    unfold f_lines. cbn [map concat]. fold (f_lines fs). rewrite <- !app_assoc.
    rewrite (head_line (f_line f) [] ls).
    + rewrite IH by (split; assumption). cbn [rev app]. rewrite <- app_assoc. reflexivity.
    + unfold f_line. apply Forall_app. split; [|constructor; [reflexivity|constructor; [reflexivity|]]].
      * eapply Forall_impl; [|exact Hn1]. intros b Hb. apply (bf_nchar b Hb).
      * eapply Forall_impl; [|exact Hv1]. intros b Hb. apply (bf_vchar b Hb).
    + unfold f_line. intros X. apply app_eq_nil in X as (_ & X). apply app_eq_nil in X as (X & _). exact (N X).
Qed.

Lemma ows_tidy v : visible (hd x61 v) = true -> visible (last v x61) = true -> ows (SP :: v) = v.
Proof.
  intros H1 H2. unfold ows. cbn [lws]. change (byte_eqb SP SP || byte_eqb SP HTAB) with true. cbv iota.
  assert (F : forall u, visible (hd x61 u) = true -> lws u = u).
  { intros [|b u] H; [reflexivity|]. cbn [hd] in H. cbn [lws]. rewrite (bf_visible b H). reflexivity. }
  rewrite (F v H1). destruct v as [|b v]; [reflexivity|].
  rewrite F; [apply rev_involutive|].
  destruct (exists_last (l := b :: v) ltac:(discriminate)) as (w & e & E). rewrite E in H2 |- *.
  rewrite last_last in H2. rewrite rev_app_distr. exact H2.
Qed.

Lemma fval_line n v : Forall (fun b => byte_eqb b COLON = false) n -> forall k, Forall (fun b => byte_eqb b COLON = false) k ->
  fval k (n ++ COLON :: v) = if bytes_eqb (lower n) k then Some (ows v) else None.
Proof.
  induction 1 as [|b n Hb _ IH]; intros [|a k] Hk; [reflexivity| | |].
  - inversion Hk as [|? ? Ha _]; subst. cbn [app fval lower map bytes_eqb].
    change (lower_byte COLON) with COLON. rewrite Ha. reflexivity.
  - cbn [app fval]. rewrite Hb. reflexivity.
  - inversion Hk as [|? ? _ Hk']; subst. cbn [app fval lower map bytes_eqb].
    destruct (byte_eqb a (lower_byte b)) eqn:E.
    + apply byte_eqb_eq in E. subst a. destruct (byte_eqb (lower_byte b) (lower_byte b)) eqn:R; [apply IH; exact Hk'|].
      rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in R. discriminate R.
    + destruct (byte_eqb (lower_byte b) a) eqn:R; [|reflexivity]. apply byte_eqb_eq in R. subst a.
      rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in E. discriminate E.
Qed.

Lemma vals_fields k fs : Forall (fun b => byte_eqb b COLON = false) k -> FieldsOk fs -> vals k (map f_line fs) = fvals k fs.
Proof.
  intros Hk. induction fs as [|f fs IH]; intros (Hn & Hv); [reflexivity|].
  inversion Hn as [|? ? (_ & Hn1) Hn']; subst. inversion Hv as [|? ? (_ & Hh & Hl) Hv']; subst.
  unfold vals, fvals. cbn [map flat_map filter]. fold (vals k (map f_line fs)). rewrite IH by (split; assumption).
  unfold f_line. cbn [app]. rewrite fval_line; [|eapply Forall_impl; [|exact Hn1]; intros b Hb; apply (bf_nchar b Hb)|exact Hk].
  rewrite (ows_tidy _ Hh Hl). unfold named. destruct (bytes_eqb (lower (fst f)) k); reflexivity.
Qed.

Lemma normal_fields q : Normal q -> FieldsOk (q_fs q).
Proof. intros H. split; [exact (n_names q H)|exact (n_values q H)]. Qed.

Lemma head_normal q y : Normal q -> head [] [] (q_bytes q ++ y) = Some (q_rl q :: map f_line (q_fs q), q_body q ++ y).
Proof.
  intros H. pose proof (normal_fields q H) as F.
  unfold q_bytes, q_head. rewrite <- !app_assoc. rewrite (head_line (q_rl q) [] []).
  - rewrite head_fields by exact F. reflexivity.
  - destruct (n_method q H) as (_ & Hm & _). destruct (n_target q H) as (u & Et & Hu). unfold q_rl. rewrite Et.
    apply Forall_app. split; [|constructor; [reflexivity|constructor; [reflexivity|apply Forall_app; split; [|repeat constructor]]]].
    + eapply Forall_impl; [|exact Hm]. intros b Hb. apply bf_vchar, bf_up_vchar, Hb.
    + eapply Forall_impl; [|exact Hu]. intros b Hb. apply bf_vchar, bf_vis_vchar, Hb.
  - unfold q_rl. destruct (n_method q H) as (N & _). intros X. apply app_eq_nil in X as (_ & X). apply app_eq_nil in X as (X & _). exact (N X).
Qed.

(** The field lines of a normal request fix where it ends, whatever the
    head's length and whatever follows the body. *)
Lemma body_normal q h y : Normal q ->
  len_body h (map f_line (q_fs q)) (q_body q ++ y) = Some (h + length (q_body q), h + length (q_body q), q_close q).
Proof.
  intros H. pose proof (normal_fields q H) as F. unfold len_body.
  rewrite !vals_fields by first [exact F|repeat constructor]. rewrite (n_te q H). fold (q_close q).
  pose proof (n_length q H) as B.
  pose proof (n_single q H (str "content-length") ltac:(right; left; reflexivity)) as S.
  destruct (fvals (str "content-length") (q_fs q)) as [|v [|? ?]]; [|destruct B as (N & D & V)|cbn in S; lia].
  - rewrite B. cbn. rewrite Nat.add_0_r. reflexivity.
  - rewrite V. replace (forallb dig v) with true by (symmetry; apply forallb_forall, Forall_forall; exact D).
    replace (length (q_body q) <=? length (q_body q ++ y)) with true by (symmetry; apply Nat.leb_le; rewrite length_app; lia).
    replace (bytes_eqb v []) with false by (destruct v; [congruence|reflexivity]). reflexivity.
Qed.

Theorem len_normal q y : Normal q -> len_read (q_bytes q ++ y) = Some (length (q_bytes q), length (q_bytes q), q_close q).
Proof.
  intros H. unfold len_read. rewrite (head_normal q y H).
  replace (length (q_bytes q ++ y) - length (q_body q ++ y)) with (length (q_head q)) by (unfold q_bytes; rewrite !length_app; lia).
  rewrite (body_normal q _ y H). unfold q_bytes. rewrite length_app. reflexivity.
Qed.

(** ** Streams of normal requests *)
Fixpoint cuts (p : nat) (qs : list nreq) : list (nat * nat * nat) :=
  match qs with
  | [] => []
  | q :: qs => let e := p + length (q_bytes q) in (p, e, e) :: (if q_close q then [] else cuts e qs)
  end.
Definition stream (qs : list nreq) : bytes := concat (map q_bytes qs).

(** [r] ends each request of the class [P] where it ends. *)
Definition Ends (P : nreq -> Prop) (r : rdesc) : Prop :=
  forall q y, P q -> r (q_bytes q ++ y) = Some (length (q_bytes q), length (q_bytes q), q_close q).

Lemma q_bytes_pos q : 0 < length (q_bytes q).
Proof. unfold q_bytes, q_head, q_rl. rewrite !length_app. cbn. lia. Qed.

Theorem stream_run P r : Ends P r -> r [] = None -> forall qs, Forall P qs -> run r (stream qs) = cuts 0 qs.
Proof.
  intros A N qs F. unfold run.
  assert (G : forall f p, length (stream qs) <= f -> go f r p (stream qs) = cuts p qs).
  { induction F as [|q qs Hq F IH]; intros f p L.
    - destruct f; [reflexivity|]. cbn. rewrite N. reflexivity.
    - unfold stream in *. cbn [map concat] in *. rewrite length_app in L. pose proof (q_bytes_pos q) as Z.
      destruct f as [|f]; [lia|]. cbn [go cuts]. rewrite (A _ _ Hq). f_equal. destruct (q_close q); [reflexivity|].
      rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. apply IH. lia. }
  apply G. lia.
Qed.

Corollary len_run qs : Forall Normal qs -> run len_read (stream qs) = cuts 0 qs.
Proof. apply stream_run; [intros q y; apply len_normal|reflexivity]. Qed.
