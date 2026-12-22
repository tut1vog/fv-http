(** * The header handlers of nginx: the table, one call, the chain

    Independent of C, CompCert, VST and of the reference reader of
    fv-http: this file does not know [NgxReq].  Bytes are their unsigned
    values.  C: nginx-1.31.10, src/http/ngx_http_request.c, the array
    [ngx_http_headers_in] (l. 80-207), the handlers (l. 1828-1990) and the
    loop of [ngx_http_process_request_headers] that calls them (l. 1501-1552).

    - [headers_in_table]: the rows of the array, with the preprocessor
      guard each one stands under.  scripts/check-headers-in-table.py
      compares it with pc-source/headers-in-table.tsv and, with the source
      tree, with the array itself.
    - [hst]: what the handlers read and write of [r->headers_in]: for each
      [ngx_table_elt_t *] field, the lines on its [next] chain, and
      [connection_type].  [hist] is a ghost: the names stored so far by the
      two handlers that refuse duplicates; no handler reads it
      ([call_hist_blind]).
    - [call_*]: what one call does to that state, handler by handler, in
      the terms of the C contracts (a field that is NULL or not, the
      returned code), [None] for NGX_ERROR.
    - [Lines]: the loop: one lookup and at most one call per line, in
      order, until a handler returns NGX_ERROR. *)

From Stdlib Require Import ZArith List Bool Lia String Ascii.
From NginxFV Require Import SpecHost SpecHash.
From NginxFV Require SpecConnType.
Import ListNotations.
Open Scope Z_scope.

(** ** The table *)

Inductive handler := PHost | PConnection | PProxyConnection | PUnique | PUserAgent | PLine.

Inductive guard := Always | GzipOrHeaders | XForwardedFor | Realip | Headers | Dav.

Record row := Row { r_name : string; r_slot : string; r_handler : handler; r_guard : guard }.

Local Open Scope string_scope.

(** [r_slot]: the field in [offsetof(ngx_http_headers_in_t, field)];
    "0" for the literal offset 0. *)
Definition headers_in_table : list row := [
  Row "Host" "host" PHost Always;
  Row "Connection" "connection" PConnection Always;
  Row "Proxy-Connection" "0" PProxyConnection Always;
  Row "If-Modified-Since" "if_modified_since" PUnique Always;
  Row "If-Unmodified-Since" "if_unmodified_since" PUnique Always;
  Row "If-Match" "if_match" PUnique Always;
  Row "If-None-Match" "if_none_match" PUnique Always;
  Row "User-Agent" "user_agent" PUserAgent Always;
  Row "Referer" "referer" PLine Always;
  Row "Content-Length" "content_length" PUnique Always;
  Row "Content-Range" "content_range" PUnique Always;
  Row "Content-Type" "content_type" PLine Always;
  Row "Range" "range" PLine Always;
  Row "If-Range" "if_range" PUnique Always;
  Row "Transfer-Encoding" "transfer_encoding" PUnique Always;
  Row "TE" "te" PLine Always;
  Row "Expect" "expect" PUnique Always;
  Row "Upgrade" "upgrade" PLine Always;
  Row "Accept-Encoding" "accept_encoding" PLine GzipOrHeaders;
  Row "Via" "via" PLine GzipOrHeaders;
  Row "Authorization" "authorization" PUnique Always;
  Row "Proxy-Authorization" "proxy_authorization" PUnique Always;
  Row "Keep-Alive" "keep_alive" PLine Always;
  Row "X-Forwarded-For" "x_forwarded_for" PLine XForwardedFor;
  Row "X-Real-IP" "x_real_ip" PLine Realip;
  Row "Accept" "accept" PLine Headers;
  Row "Accept-Language" "accept_language" PLine Headers;
  Row "Depth" "depth" PLine Dav;
  Row "Destination" "destination" PLine Dav;
  Row "Overwrite" "overwrite" PLine Dav;
  Row "Date" "date" PLine Dav;
  Row "Cookie" "cookie" PLine Always ].

Local Close Scope string_scope.

Definition codes (s : string) : list Z := map (fun a => Z.of_nat (nat_of_ascii a)) (list_ascii_of_string s).

(** The key of a row: [ngx_hash_init] stores the lowercased name. *)
Definition r_key (r : row) : list Z := lower (codes (r_name r)).

(** The build: which guards hold. *)
Definition enabled (on : guard -> bool) (r : row) : bool :=
  match r_guard r with Always => true | g => on g end.

Definition target := (handler * string)%type.
Definition r_target (r : row) : target := (r_handler r, r_slot r).

Definition rows (on : guard -> bool) : list row := filter (enabled on) headers_in_table.

(** The lookup by name, without the hash. *)
Definition lookup (on : guard -> bool) (k : list Z) : option target :=
  find_bucket target (map (fun r => (r_key r, r_target r)) (rows on)) k.

(** ** The running hash table *)

(** [cmcf->headers_in_hash] at run time: a table as [ngx_hash_init]
    builds it ([SpecHash.well_formed]) that holds exactly the rows of the
    build.  This is the premise that [ngx_http_init_headers_in_hash] ran
    and nothing changed the table since. *)
Record RunTable (on : guard -> bool) (T : table target) : Prop := mkRunTable {
  rt_nonempty : T <> [];
  rt_wf : well_formed target T;
  rt_rows : forall k x, In (k, x) (entries target T) <-> exists r, In r (rows on) /\ k = r_key r /\ x = r_target r }.

Lemma keys_nodup_b : (fix nd (l : list (list Z)) := match l with
  | [] => true | a :: l' => negb (existsb (fun b => if list_eq_dec Z.eq_dec a b then true else false) l') && nd l' end)
  (map r_key headers_in_table) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma keys_nodup : NoDup (map r_key headers_in_table).
Proof.
  pose proof keys_nodup_b as H. induction (map r_key headers_in_table) as [|a l IH]; [constructor|].
  apply andb_true_iff in H as [H1 H2]. constructor; [|exact (IH H2)].
  intros Hin. apply negb_true_iff in H1. rewrite (proj2 (existsb_exists _ _)) in H1; [discriminate H1|].
  exists a. split; [exact Hin|]. destruct (list_eq_dec Z.eq_dec a a); [reflexivity|contradiction].
Qed.

Lemma nodup_filter {A B} (f : A -> B) (p : A -> bool) l : NoDup (map f l) -> NoDup (map f (filter p l)).
Proof.
  induction l as [|a l IH]; intros H; [constructor|]. inversion H as [|? ? Hn Hd]; subst. cbn [filter].
  destruct (p a); [|exact (IH Hd)]. cbn [map]. constructor; [|exact (IH Hd)].
  intros Hin. apply Hn. apply in_map_iff in Hin as (b & E & Hb). apply filter_In in Hb as [Hb _].
  rewrite <- E. apply in_map. exact Hb.
Qed.

Lemma lookup_some on k x : lookup on k = Some x <-> exists r, In r (rows on) /\ k = r_key r /\ x = r_target r.
Proof.
  unfold lookup. split.
  - intros H. apply find_bucket_In in H. apply in_map_iff in H as (r & E & Hr). injection E as <- <-. eauto.
  - intros (r & Hr & -> & ->). apply find_bucket_unique.
    + rewrite map_map. cbn [fst]. apply nodup_filter, keys_nodup.
    + apply in_map_iff. exists r. split; [reflexivity|exact Hr].
Qed.

Lemma rows_in on r : In r (rows on) -> In r headers_in_table.
Proof. unfold rows. generalize headers_in_table. intros l H. exact (proj1 (proj1 (filter_In (enabled on) r l) H)). Qed.

(** IV26: the lookup [ngx_hash_find] makes in the running table, with the
    lowercase name and its hash, finds the row of the static table. *)
Theorem dispatch_static on T k : RunTable on T -> hash_find target T (ngx_hash_val k) k = lookup on k.
Proof.
  intros [Hn Hw Hr].
  assert (E : forall x, hash_find target T (ngx_hash_val k) k = Some x <-> lookup on k = Some x).
  { intros x. rewrite (hash_find_correct target T k x Hn Hw), Hr. symmetry. apply lookup_some. }
  destruct (hash_find target T (ngx_hash_val k) k) as [x|] eqn:A.
  - symmetry. apply E. reflexivity.
  - destruct (lookup on k) as [x|] eqn:B; [|reflexivity]. exact (proj2 (E x) eq_refl).
Qed.

(** Such a table exists for every build: one bucket. *)
Definition one_bucket (on : guard -> bool) : table target := [Some (map (fun r => (r_key r, r_target r)) (rows on))].

Lemma entries_one on : entries target (one_bucket on) = map (fun r => (r_key r, r_target r)) (rows on).
Proof. apply app_nil_r. Qed.

Theorem run_table_exists on : RunTable on (one_bucket on).
Proof.
  split.
  - discriminate.
  - split.
    + intros [|[|i]] es n v H _; try discriminate H. cbn [length one_bucket]. rewrite Z.mod_1_r. reflexivity.
    + rewrite entries_one, map_map. cbn [fst].
      apply nodup_filter, keys_nodup.
  - intros k x. rewrite entries_one, in_map_iff. split.
    + intros (r & E & Hr). injection E as <- <-. eauto.
    + intros (r & Hr & -> & ->). eauto.
Qed.

(** ** The state and one call *)

(** A stored line: the name and the value as received. *)
Definition line := (list Z * list Z)%type.

Record hst := mkHst { slots : string -> list line; ctype : Z; hist : list (list Z) }.

Definition hst0 : hst := mkHst (fun _ => []) 0 [].

Definition key (l : line) : list Z := lower (fst l).

Definition set_slot (s : hst) (f : string) (ls : list line) : string -> list line :=
  fun g => if String.eqb g f then ls else slots s g.

(** The line goes to the end of the field's chain; with [track], its name
    to the ghost. *)
Definition push (s : hst) (f : string) (l : line) : hst :=
  mkHst (set_slot s f (slots s f ++ [l])) (ctype s) (hist s).
Definition push_once (s : hst) (f : string) (l : line) : hst :=
  mkHst (set_slot s f [l]) (ctype s) (key l :: hist s).

(** [ngx_http_process_unique_header_line]: NULL: stored, NGX_OK; else 400. *)
Definition call_unique (f : string) (l : line) (s : hst) : option hst :=
  match slots s f with [] => Some (push_once s f l) | _ :: _ => None end.

(** [ngx_http_process_header_line]: appended. *)
Definition call_line (f : string) (l : line) (s : hst) : option hst := Some (push s f l).

(** [ngx_http_process_connection]: appended; the type from this line's
    value and the NUL the caller wrote after it. *)
Definition call_connection (f : string) (l : line) (s : hst) : option hst :=
  Some (mkHst (slots (push s f l))
              (match SpecConnType.conn_type (snd l ++ [0]) with Some k => k | None => ctype s end) (hist s)).

(** [ngx_http_process_proxy_connection]: refused from HTTP/2.0 on. *)
Definition call_proxy_connection (ver : Z) (s : hst) : option hst := if 2000 <=? ver then None else Some s.

(** [ngx_http_process_user_agent]: appended; its browser flags are not
    represented. *)
Definition call_user_agent (f : string) (l : line) (s : hst) : option hst := Some (push s f l).

(** [ngx_http_process_host]: the field [host] (the offset is ignored);
    refused when it is set or when [ngx_http_validate_host] declines.
    That [ngx_http_validate_host] does not run out of memory and
    [ngx_http_set_virtual_server] succeeds is part of this contract. *)
Definition call_host (l : line) (s : hst) : option hst :=
  match slots s "host"%string with
  | [] => match host_model (snd l) with Some _ => Some (push_once s "host"%string l) | None => None end
  | _ :: _ => None
  end.

(** ** The program side: what calls and lookups do *)

(** [Call h f l s o]: the handler [h], called with the field [f] and the
    line [l] in the state [s], ends in [o].  [Disp k x]: the lookup of the
    name [k] gives [x]. *)
Definition CallR := handler -> string -> line -> hst -> option hst -> Prop.
Definition DispR := list Z -> option target -> Prop.

(** What is asked of each handler, one statement each. *)
Definition UniqueC (Call : CallR) : Prop := forall f l s o, Call PUnique f l s o -> o = call_unique f l s.
Definition ConnectionC (Call : CallR) : Prop := forall f l s o, Call PConnection f l s o -> o = call_connection f l s.
Definition LineC (Call : CallR) : Prop := forall f l s o, Call PLine f l s o -> o = call_line f l s.
Definition HostC (Call : CallR) : Prop := forall f l s o, Call PHost f l s o -> o = call_host l s.
Definition UserAgentC (Call : CallR) : Prop := forall f l s o, Call PUserAgent f l s o -> o = call_user_agent f l s.
(** Each call happens in a request of some version; for HTTP/1 it is
    below 2000. *)
Definition ProxyConnectionC (Call : CallR) : Prop :=
  forall f l s o, Call PProxyConnection f l s o -> exists ver, ver < 2000 /\ o = call_proxy_connection ver s.

Definition DispatchC (on : guard -> bool) (Disp : DispR) : Prop := forall k x, Disp k x -> x = lookup on k.

(** One line: looked up; not in the table: nothing; else the handler. *)
Definition Handle1 (Call : CallR) (Disp : DispR) (l : line) (s : hst) (o : option hst) : Prop :=
  exists x, Disp (key l) x /\ match x with None => o = Some s | Some (h, f) => Call h f l s o end.

(** The lines in order, up to the first refusal. *)
Inductive Lines (Call : CallR) (Disp : DispR) : list line -> hst -> option hst -> Prop :=
| LNil s : Lines Call Disp [] s (Some s)
| LStop l ls s : Handle1 Call Disp l s None -> Lines Call Disp (l :: ls) s None
| LNext l ls s s' o : Handle1 Call Disp l s (Some s') -> Lines Call Disp ls s' o -> Lines Call Disp (l :: ls) s o.

(** IV27: composition over a split of the lines. *)
Theorem lines_app Call Disp a : forall b s s' o,
  Lines Call Disp a s (Some s') -> Lines Call Disp b s' o -> Lines Call Disp (a ++ b) s o.
Proof.
  induction a as [|l a IH]; intros b s s' o H K.
  - inversion H; subst. exact K.
  - inversion H; subst. cbn [app]. eapply LNext; [eassumption|]. eapply IH; eassumption.
Qed.

Theorem lines_app_stop Call Disp a b s : Lines Call Disp a s None -> Lines Call Disp (a ++ b) s None.
Proof.
  revert s. induction a as [|l a IH]; intros s H; [inversion H|].
  inversion H; subst; cbn [app]; [apply LStop; assumption|]. eapply LNext; [eassumption|]. apply IH. assumption.
Qed.

(** ** The contracts at the function model: not empty *)

Definition call_fun (ver : Z) (h : handler) (f : string) (l : line) (s : hst) : option hst :=
  match h with
  | PHost => call_host l s
  | PConnection => call_connection f l s
  | PProxyConnection => call_proxy_connection ver s
  | PUnique => call_unique f l s
  | PUserAgent => call_user_agent f l s
  | PLine => call_line f l s
  end.

(** The ghost is not read: with another history, the same answer and the
    same fields. *)
Definition vis (o : option hst) : option ((string -> list line) * Z) := option_map (fun s => (slots s, ctype s)) o.
Theorem call_hist_blind ver h f l s g :
  vis (call_fun ver h f l (mkHst (slots s) (ctype s) g)) = vis (call_fun ver h f l s).
Proof.
  destruct h; cbn; unfold call_host, call_unique, call_proxy_connection; cbn [slots]; try reflexivity.
  - destruct (slots s "host"%string); [|reflexivity]. destruct (host_model (snd l)); reflexivity.
  - destruct (2000 <=? ver); reflexivity.
  - destruct (slots s f); reflexivity.
Qed.

(** Where calls and lookups answer, the loop does: on the lines [P] when
    the calls keep a state property [J]. *)
Theorem lines_total Call Disp (P : line -> Prop) (J : hst -> Prop) :
  (forall h f l s, P l -> J s -> exists o, Call h f l s o /\ match o with Some s' => J s' | None => True end) ->
  (forall k, exists x, Disp k x) ->
  forall ls s, Forall P ls -> J s -> exists o, Lines Call Disp ls s o.
Proof.
  intros HC HD ls. induction ls as [|l ls IH]; intros s HP Js; [eexists; constructor|].
  inversion HP as [|? ? Pl Pls]; subst. destruct (HD (key l)) as [x Hx].
  assert (E : exists o, Handle1 Call Disp l s o /\ match o with Some s' => J s' | None => True end).
  { destruct x as [[h f]|].
    - destruct (HC h f l s Pl Js) as (o & Ho & Jo). exists o. split; [|exact Jo]. exists (Some (h, f)). split; assumption.
    - exists (Some s). split; [|exact Js]. exists None. split; [exact Hx|reflexivity]. }
  destruct E as ([s'|] & E & Jo); [|exists None; constructor; exact E].
  destruct (IH s' Pls Jo) as [o Ho]. exists o. econstructor; eassumption.
Qed.
