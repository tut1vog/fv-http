(** * nginx 1.31.10: keeping the client connection open

    RFC 9112 §9.3 decides persistence from the request: HTTP/1.1 persists
    unless a "close" connection option is present; HTTP/1.0 persists only
    with "keep-alive" ([Spec.persistent]).  §9.6: "A server that receives
    a "close" connection option MUST initiate closure of the connection
    ... after it sends the final response to the request that contained
    the "close" connection option ... The server MUST NOT process any
    further requests received on that connection."  Closing earlier is
    always allowed.

    nginx ([ngx_http_process_connection], src/http/ngx_http_request.c)
    looks at each Connection field line on its own: if the value contains
    "close" anywhere, case-insensitively ([ngx_strcasestrn]), the request
    is marked close; else if it contains "keep-alive", keep-alive; the
    last such line wins.  [ngx_http_update_location_config] then sets
    [r->keepalive]: HTTP/1.1 or later by default, off for close, on for
    keep-alive; configuration (keepalive_timeout 0, keepalive_requests,
    keepalive_time, the MSIE6 and Safari workarounds), errors, and an
    HTTP/1.0 client with a response of unknown length can only turn it
    off ([cfg] below).

    Results:
    - [ngx_keep_no_conn]: without a Connection field, nginx keeps the
      connection exactly when RFC 9112 §9.3 says it persists (up to [cfg]).
    - [ngx_keep_close_one]: with one Connection field line, a "close"
      option makes nginx close, as §9.6 requires.
    - [ngx_keep_closes_only_by_cfg]: configuration only ever closes.
    - Deviations: [ngx_conn_dev_two_lines]: "Connection: close" followed
      by a second line "Connection: keep-alive" (one list, "close,
      keep-alive", RFC 9110 §5.3) keeps the connection open and nginx goes
      on to the next request, against §9.6; [ngx_conn_dev_10_substring]: an
      HTTP/1.0 request with "Connection: x-keep-alive" (no keep-alive
      option) is kept open.  The opposite mistake ("Connection: x-close"
      closes, [ngx_conn_lim_substring_close]) is allowed. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec.
From FvHttp Require NgxReq.
Import ListNotations.
Import String.StringSyntax.

Local Open Scope string_scope.

Definition s2b (s : String.string) : bytes := NgxReq.s2b s.

(** ** [ngx_strcasestrn] *)

Fixpoint suffixes (u : bytes) : list bytes :=
  match u with [] => [[]] | b :: u' => u :: suffixes u' end.

Definition prefixb (s u : bytes) : bool := bytes_eqb s (firstn (length s) u).

(** [s] is given in lowercase. *)
Definition contains_ci (v s : bytes) : bool := existsb (prefixb s) (suffixes (lower v)).

Lemma suffixes_app a y : In y (suffixes (a ++ y)).
Proof. induction a as [|b a IH]; [destruct y; simpl; auto|]. simpl. right. exact IH. Qed.

Lemma contains_infix v a e c s : v = a ++ e ++ c -> lower e = s -> contains_ci v s = true.
Proof.
  intros -> He. unfold contains_ci. apply existsb_exists. exists (s ++ lower c). split.
  - unfold lower. rewrite !map_app. fold (lower e). rewrite He. apply suffixes_app.
  - unfold prefixb. rewrite firstn_app, Nat.sub_diag, firstn_all. simpl. rewrite app_nil_r.
    apply bytes_eqb_eq. reflexivity.
Qed.

(** ** Where list elements sit in the value *)

Definition infix (p x : bytes) : Prop := exists a c, x = a ++ p ++ c.

Lemma cons_hd_ok b u L :
  (forall p, In p L -> infix p u) -> (exists p0 ps c, L = p0 :: ps /\ u = p0 ++ c) ->
  (forall p, In p (cons_hd b L) -> infix p (b :: u)) /\
  (exists p ps c, cons_hd b L = p :: ps /\ b :: u = p ++ c).
Proof.
  intros Hin (p0 & ps & c & -> & Hu). cbn [cons_hd]. split.
  - intros p [<-|Hp].
    + exists [], c. rewrite Hu. reflexivity.
    + destruct (Hin p (or_intror Hp)) as (a & d & Ha). exists (b :: a), d. rewrite Ha. reflexivity.
  - exists (b :: p0), ps, c. split; [reflexivity|]. rewrite Hu. reflexivity.
Qed.

Lemma nil_cons_ok b u L :
  (forall p, In p L -> infix p u) ->
  (forall p, In p ([] :: L) -> infix p (b :: u)) /\
  (exists p ps c, [] :: L = p :: ps /\ b :: u = p ++ c).
Proof.
  intros Hin. split.
  - intros p [<-|Hp].
    + exists [], (b :: u). reflexivity.
    + destruct (Hin p Hp) as (a & d & Ha). exists (b :: a), d. rewrite Ha. reflexivity.
  - exists [], L, (b :: u). split; reflexivity.
Qed.

Lemma split_infix x : forall q e,
  (forall p, In p (split_list_aux q e x) -> infix p x) /\
  (exists p ps c, split_list_aux q e x = p :: ps /\ x = p ++ c).
Proof.
  induction x as [|b u IH]; intros q e.
  - cbn [split_list_aux]. split.
    + intros p [<-|[]]. exists [], []. reflexivity.
    + exists [], [], []. split; reflexivity.
  - cbn [split_list_aux].
    destruct q, e; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      first [ apply nil_cons_ok; apply IH
            | apply cons_hd_ok; [apply IH|apply IH] ].
Qed.

Lemma ltrim_suffix u : exists w, u = w ++ ltrim u.
Proof.
  induction u as [|b u IH]; [exists []; reflexivity|]. cbn [ltrim].
  destruct (is_sp_htab b).
  - destruct IH as [w Hw]. exists (b :: w). rewrite Hw at 1. reflexivity.
  - exists []. reflexivity.
Qed.

Lemma trim_infix u : infix (trim u) u.
Proof.
  unfold trim, rtrim. destruct (ltrim_suffix u) as [w1 H1].
  destruct (ltrim_suffix (rev (ltrim u))) as [w2 H2].
  exists w1, (rev w2). rewrite H1 at 1. f_equal.
  transitivity (rev (rev (ltrim u))); [symmetry; apply rev_involutive|].
  rewrite H2 at 1. rewrite rev_app_distr. reflexivity.
Qed.

Lemma elem_infix v e : In e (list_elems [v]) -> infix e v.
Proof.
  unfold list_elems. cbn [flat_map]. rewrite app_nil_r. intros H.
  apply filter_In in H as [H _]. apply in_map_iff in H as (p & <- & Hp).
  destruct (proj1 (split_infix v false false) p Hp) as (a & c & Hv).
  destruct (trim_infix p) as (a' & c' & Hp').
  exists (a ++ a'), (c' ++ c). rewrite Hv. rewrite Hp' at 1. rewrite <- !app_assoc. reflexivity.
Qed.

(** ** The model *)

Inductive ctype := CTNone | CTClose | CTKeep.

Definition s_keep_alive_l : bytes := s_keep_alive.

Definition vstep (t : ctype) (v : bytes) : ctype :=
  if contains_ci v s_close then CTClose
  else if contains_ci v s_keep_alive then CTKeep else t.

Definition ngx_conn_step (t : ctype) (f : field) : ctype :=
  if bytes_eqb (lower (fst f)) s_connection then vstep t (snd f) else t.

Definition ngx_ctype (fs : list field) : ctype := fold_left ngx_conn_step fs CTNone.

(** [cfg]: none of the configuration checks, errors or framing needs
    turned keep-alive off. *)
Definition ngx_keep (minor : nat) (fs : list field) (cfg : bool) : bool :=
  cfg && match ngx_ctype fs with CTNone => 1 <=? minor | CTClose => false | CTKeep => true end.

Lemma ctype_vals fs : forall t,
  fold_left ngx_conn_step fs t = fold_left vstep (field_values s_connection fs) t.
Proof.
  induction fs as [|[n v] fs IH]; intros t; [reflexivity|].
  unfold field_values. cbn [fold_left filter fst]. unfold ngx_conn_step at 2. cbn [fst snd].
  destruct (bytes_eqb (lower n) s_connection); cbn [map fold_left snd]; apply IH.
Qed.

(** ** Results *)

Theorem ngx_keep_no_conn minor fs : field_values s_connection fs = [] ->
  ngx_keep minor fs true = persistent minor fs.
Proof.
  intros H. unfold ngx_keep, ngx_ctype. rewrite ctype_vals, H.
  unfold persistent, conn_options. rewrite H. cbn. destruct minor; reflexivity.
Qed.

Theorem ngx_keep_close_one minor fs v cfg :
  field_values s_connection fs = [v] -> In s_close (conn_options fs) -> ngx_keep minor fs cfg = false.
Proof.
  intros Hv Hc. unfold ngx_keep, ngx_ctype. rewrite ctype_vals, Hv. cbn [fold_left].
  unfold conn_options in Hc. rewrite Hv in Hc. apply in_map_iff in Hc as (e & He & Hin).
  destruct (elem_infix v e Hin) as (a & c & Hv').
  unfold vstep. rewrite (contains_infix v a e c s_close Hv' He). apply andb_false_r.
Qed.

Theorem ngx_keep_closes_only_by_cfg minor fs : ngx_keep minor fs false = false.
Proof. reflexivity. Qed.

(** ** Deviations *)

Definition conn (v : String.string) : field := (s2b "Connection", s2b v).
Definition host : field := (s2b "Host", s2b "a").

Example ngx_conn_dev_two_lines :
  let fs := [host; conn "close"; conn "keep-alive"] in
  In s_close (conn_options fs) /\ persistent 1 fs = false /\ ngx_keep 1 fs true = true.
Proof. vm_compute. split; [auto 20|split; reflexivity]. Qed.

Example ngx_conn_dev_10_substring :
  let fs := [host; conn "x-keep-alive"] in
  persistent 0 fs = false /\ ngx_keep 0 fs true = true.
Proof. vm_compute. split; reflexivity. Qed.

Example ngx_conn_lim_substring_close :
  let fs := [host; conn "x-close"] in
  persistent 1 fs = true /\ ngx_keep 1 fs true = false.
Proof. vm_compute. split; reflexivity. Qed.
