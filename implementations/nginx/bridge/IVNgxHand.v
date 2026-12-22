(** * IV23-IV30: nginx's header handlers, from single calls to [HandR]

    Row N8i of docs/pc-evidence.tsv assumed the whole of
    [HandR fs o -> o = t_handle fs].  Here [HandR] is [HandP Call Disp],
    the loop of [ngx_http_process_request_headers] over a relation [Call]
    of single handler calls and a relation [Disp] of table lookups
    (model/SpecHeadersIn.v, which does not know [NgxReq]), and the
    inclusion is proved from one contract per handler and one about the
    table:

    - [unique_refines] (IV24, closure row M11): the C-level answer of
      [ngx_http_process_unique_header_line] on a represented state is
      [NgxReq.handle]'s on a unique name: the field at the row's offset is
      NULL exactly when the name was not seen;
    - [connection_refines] (IV25): [ngx_http_process_connection]'s is
      [BridgeConn.c_handle]'s;
    - [call_refines]: one line, whatever its row, and a line of no row;
    - [lines_refine] (IV27, IV28): the loop, by induction, with the
      representation invariant [Wf];
    - [hand_contract]: hence [HandP] is in the graph of [t_handle];
      [local_contracts_h]: the five local contracts with this [HandR] and
      IV-II-A's [CloseK].

    Premises left ([HandlerContracts]): the calls of the six handlers and
    the lookup.  Two calls (unique, Connection) and the plain append have
    VST proofs (e2e/HandLink.v reads the first two off the contracts);
    host, User-Agent, Proxy-Connection and the building of the table are
    registered obligations (docs/iv-v3.md).  No axiom. *)
From Stdlib Require Import List ZArith Lia Bool.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec NgxReq.
From NginxFV Require SpecHost SpecHash SpecConnType SpecHeadersIn.
From FvNgxBridge Require Import ReqLineStep.
From FvNgxBridge Require BridgeConn BridgeHost ImplDecide PCNgxDecide IVNgxClose.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope nat_scope.

Module S := NginxFV.SpecHeadersIn.
Module D := ImplDecide.
Module BC := BridgeConn.

(** ** Bytes *)

Lemma tolower_zs b : SpecHost.tolower (bz b) = bz (lower_byte b).
Proof. destruct b; reflexivity. Qed.

Lemma lower_zs n : SpecHash.lower (zs n) = zs (lower n).
Proof.
  unfold SpecHash.lower, zs, lower. rewrite !map_map. apply map_ext. exact tolower_zs.
Qed.

Lemma eqb_refl u : bytes_eqb u u = true.
Proof. induction u as [|a u IH]; [reflexivity|]. cbn [bytes_eqb]. rewrite IH, andb_true_r. destruct a; reflexivity. Qed.

Lemma eqb_iff u v : bytes_eqb u v = true <-> u = v.
Proof. split; [apply BC.bytes_eqb_eq|]. intros ->. apply eqb_refl. Qed.

(** ** The representation *)

Definition zline (f : field) : S.line := (zs (fst f), zs (snd f)).

Lemma key_zline f : S.key (zline f) = zs (lower (fst f)).
Proof. apply lower_zs. Qed.

Local Open Scope string_scope.

(** What the later stages read of [r->headers_in]: the first line of the
    three fields, and [connection_type]. *)
Definition first_val (s : S.hst) (f : String.string) : option bytes :=
  option_map (fun l : S.line => D.bs (snd l)) (hd_error (S.slots s f)).

Definition nix_of (s : S.hst) : nix :=
  mkNix (first_val s "host") (first_val s "content_length") (first_val s "transfer_encoding")
        (Z.to_nat (S.ctype s)) (map D.bs (S.hist s)).

Definition tracked (r : S.row) : bool := match S.r_handler r with S.PHost | S.PUnique => true | _ => false end.

(** The history the reference reader keeps is what the pointers say: the
    field of a row that refuses duplicates is NULL exactly when the row's
    name is not in the history. *)
Record Wf (s : S.hst) : Prop := mkWf {
  wf_seen : forall r, In r S.headers_in_table -> tracked r = true ->
            (S.slots s (S.r_slot r) = [] <-> ~ In (S.r_key r) (S.hist s));
  wf_bytes : Forall (fun k => exists n, k = zs n) (S.hist s) }.

Lemma wf0 : Wf S.hst0.
Proof. split; [intros; cbn; tauto|constructor]. Qed.

(** ** The static table, by computation *)

(** What the reference reader makes of a row's name. *)
Definition row_ok (r : S.row) : bool :=
  let n := D.bs (S.r_key r) in
  let f := S.r_slot r in
  match S.r_handler r with
  | S.PHost => bytes_eqb n (s2b "host") && String.eqb f "host"
  | S.PConnection => bytes_eqb n (s2b "connection") && String.eqb f "connection"
  | S.PUnique =>
      negb (bytes_eqb n (s2b "host")) && existsb (bytes_eqb n) unique_names &&
      negb (bytes_eqb n (s2b "connection")) && negb (String.eqb f "host") &&
      Bool.eqb (bytes_eqb n (s2b "content-length")) (String.eqb f "content_length") &&
      Bool.eqb (bytes_eqb n (s2b "transfer-encoding")) (String.eqb f "transfer_encoding")
  | _ =>
      negb (bytes_eqb n (s2b "host")) && negb (existsb (bytes_eqb n) unique_names) &&
      negb (bytes_eqb n (s2b "connection")) && negb (String.eqb f "host") &&
      negb (String.eqb f "content_length") && negb (String.eqb f "transfer_encoding")
  end.

Lemma rows_ok : forallb row_ok S.headers_in_table = true.
Proof. vm_compute. reflexivity. Qed.

(** No two rows share a field, when one of them refuses duplicates. *)
Definition zeqb (a b : list Z) : bool := if list_eq_dec Z.eq_dec a b then true else false.
Lemma zeqb_eq a b : zeqb a b = true -> a = b.
Proof. unfold zeqb. destruct (list_eq_dec Z.eq_dec a b); [auto|discriminate]. Qed.

Lemma slots_apart_b : forallb (fun r => forallb (fun r' =>
    negb (tracked r') || negb (String.eqb (S.r_slot r') (S.r_slot r)) || zeqb (S.r_key r) (S.r_key r'))
  S.headers_in_table) S.headers_in_table = true.
Proof. vm_compute. reflexivity. Qed.

Lemma slots_apart r r' : In r S.headers_in_table -> In r' S.headers_in_table -> tracked r' = true ->
  S.r_slot r' = S.r_slot r -> S.r_key r = S.r_key r'.
Proof.
  intros H H' T E. pose proof (proj1 (forallb_forall _ _) slots_apart_b r H) as A. cbv beta in A.
  pose proof (proj1 (forallb_forall _ _) A r' H') as B. cbv beta in B.
  rewrite T, E, String.eqb_refl in B. exact (zeqb_eq _ _ B).
Qed.

(** Every name the reference reader treats specially has a row that no
    build leaves out. *)
Lemma special_rows_b : forallb (fun u => existsb (fun r =>
    match S.r_guard r with S.Always => zeqb (S.r_key r) (zs u) | _ => false end) S.headers_in_table)
  (s2b "host" :: s2b "connection" :: unique_names) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma special_rows on u : In u (s2b "host" :: s2b "connection" :: unique_names) -> S.lookup on (zs u) <> None.
Proof.
  intros H. pose proof (proj1 (forallb_forall _ _) special_rows_b u H) as A. cbv beta in A.
  apply existsb_exists in A as (r & Hr & B). destruct (S.r_guard r) eqn:G; try discriminate B.
  apply zeqb_eq in B. intros N.
  assert (Hs : S.lookup on (zs u) = Some (S.r_target r)).
  { apply S.lookup_some. exists r. split; [|split; [symmetry; exact B|reflexivity]].
    apply filter_In. split; [exact Hr|]. unfold S.enabled. rewrite G. reflexivity. }
  rewrite Hs in N. discriminate N.
Qed.

(** ** Seen names and NULL fields *)

Lemma seen_slot s (f : field) r : Wf s -> In r S.headers_in_table -> tracked r = true -> zs (lower (fst f)) = S.r_key r ->
  seen (lower (fst f)) (nix_of s) = match S.slots s (S.r_slot r) with [] => false | _ :: _ => true end.
Proof.
  intros [W B] Hr T K. unfold seen, nix_of. cbn [n_seen].
  assert (E : existsb (bytes_eqb (lower (fst f))) (map D.bs (S.hist s)) = true <-> In (S.r_key r) (S.hist s)).
  { rewrite existsb_exists. split.
    - intros (x & Hx & Q). apply eqb_iff in Q. subst x. apply in_map_iff in Hx as (k & Q & Hk).
      destruct (proj1 (Forall_forall _ _) B k Hk) as [n ->]. rewrite D.bs_zs in Q. subst n. rewrite <- K. exact Hk.
    - intros Hk. exists (lower (fst f)). split; [|apply eqb_refl]. apply in_map_iff. exists (S.r_key r).
      split; [|exact Hk]. rewrite <- K. apply D.bs_zs. }
  pose proof (W r Hr T) as W1. destruct (S.slots s (S.r_slot r)) as [|l ls].
  - apply not_true_is_false. intros H. exact (proj1 W1 eq_refl (proj1 E H)).
  - apply E. destruct (in_dec (list_eq_dec Z.eq_dec) (S.r_key r) (S.hist s)) as [H|H]; [exact H|].
    discriminate (proj2 W1 H).
Qed.

Lemma wf_push_once s (f : field) r : Wf s -> In r S.headers_in_table -> tracked r = true -> zs (lower (fst f)) = S.r_key r ->
  Wf (S.push_once s (S.r_slot r) (zline f)).
Proof.
  intros [W B] Hr T K. split.
  - intros r' Hr' T'. unfold S.push_once. cbn [S.slots S.hist]. unfold S.set_slot. rewrite key_zline, K.
    destruct (String.eqb_spec (S.r_slot r') (S.r_slot r)) as [E|E].
    + rewrite (slots_apart r r' Hr Hr' T' E). split; [discriminate|]. intros N. exfalso. apply N. left. reflexivity.
    + rewrite (W r' Hr' T'). cbn [In]. split; [|tauto]. intros N [Q|Q]; [|exact (N Q)].
      apply E. pose proof S.keys_nodup as ND. 
      assert (r = r').
      { clear -ND Hr Hr' Q. induction S.headers_in_table as [|a l IH]; [destruct Hr|].
        cbn [map] in ND. inversion ND as [|? ? Hn Hd]; subst.
        destruct Hr as [->|Hr], Hr' as [->|Hr']; [reflexivity| | |exact (IH Hr Hr' Hd)].
        - exfalso. apply Hn. rewrite Q. apply in_map. exact Hr'.
        - exfalso. apply Hn. rewrite <- Q. apply in_map. exact Hr. }
      subst r'. reflexivity.
  - constructor; [|exact B]. exists (lower (fst f)). apply key_zline.
Qed.

Lemma wf_untracked s sl ct ls r : Wf s -> In r S.headers_in_table -> tracked r = false ->
  sl = S.set_slot s (S.r_slot r) ls -> Wf (S.mkHst sl ct (S.hist s)).
Proof.
  intros [W B] Hr T ->. split; [|exact B]. intros r' Hr' T'. cbn [S.slots S.hist]. unfold S.set_slot.
  destruct (String.eqb_spec (S.r_slot r') (S.r_slot r)) as [E|E]; [|exact (W r' Hr' T')].
  exfalso. pose proof (slots_apart r r' Hr Hr' T' E) as Q.
  assert (r = r').
  { pose proof S.keys_nodup as ND. clear -ND Hr Hr' Q. induction S.headers_in_table as [|a l IH]; [destruct Hr|].
    cbn [map] in ND. inversion ND as [|? ? Hn Hd]; subst.
    destruct Hr as [->|Hr], Hr' as [->|Hr']; [reflexivity| | |exact (IH Hr Hr' Hd)].
    - exfalso. apply Hn. rewrite Q. apply in_map. exact Hr'.
    - exfalso. apply Hn. rewrite <- Q. apply in_map. exact Hr. }
  subst r'. rewrite T in T'. discriminate T'.
Qed.

Lemma first_set s f ls ct g h : first_val (S.mkHst (S.set_slot s f ls) ct h) g =
  if String.eqb g f then option_map (fun l : S.line => D.bs (snd l)) (hd_error ls) else first_val s g.
Proof. unfold first_val, S.set_slot. cbn [S.slots]. destruct (String.eqb g f); reflexivity. Qed.

Lemma nix_set s f ls ct h : nix_of (S.mkHst (S.set_slot s f ls) ct h) =
  let v g := if String.eqb f g then option_map (fun l : S.line => D.bs (snd l)) (hd_error ls) else first_val s g in
  mkNix (v "host") (v "content_length") (v "transfer_encoding") (Z.to_nat ct) (map D.bs h).
Proof. unfold nix_of. rewrite !first_set, !(String.eqb_sym _ f). reflexivity. Qed.

(** ** IV24, IV25: single calls *)

(** The answer of a call agrees with the reference reader's. *)
Definition Agrees (s : S.hst) (f : field) (o : option S.hst) : Prop :=
  BC.c_handle (nix_of s) f = option_map nix_of o /\ match o with Some s' => Wf s' | None => True end.

Lemma row_facts r (f : field) : In r S.headers_in_table -> zs (lower (fst f)) = S.r_key r ->
  D.bs (S.r_key r) = lower (fst f) /\ row_ok r = true.
Proof.
  intros Hr K. split; [rewrite <- K; apply D.bs_zs|]. exact (proj1 (forallb_forall _ _) rows_ok r Hr).
Qed.

Ltac boolsplit H := repeat (apply andb_true_iff in H as [H ?]);
  repeat match goal with X : negb _ = true |- _ => apply negb_true_iff in X end;
  repeat match goal with X : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in X end.

(** M11: [ngx_http_process_unique_header_line] and [NgxReq.handle]. *)
Theorem unique_refines s (f : field) r : Wf s -> In r S.headers_in_table -> S.r_handler r = S.PUnique ->
  zs (lower (fst f)) = S.r_key r ->
  handle (nix_of s) f = option_map nix_of (S.call_unique (S.r_slot r) (zline f) s) /\
  Agrees s f (S.call_unique (S.r_slot r) (zline f) s).
Proof.
  intros W Hr H K. assert (T : tracked r = true) by (unfold tracked; rewrite H; reflexivity).
  destruct (row_facts r f Hr K) as [N O]. unfold row_ok in O. rewrite H, N in O. cbv zeta in O. boolsplit O.
  pose proof (seen_slot s f r W Hr T K) as Q.
  assert (E : handle (nix_of s) f = option_map nix_of (S.call_unique (S.r_slot r) (zline f) s)).
  { unfold handle. cbv zeta.
    repeat match goal with X : bytes_eqb (lower (fst f)) _ = _ |- _ => rewrite X end.
    match goal with X : existsb _ unique_names = true |- _ => rewrite X end.
    rewrite Q. unfold S.call_unique. destruct (S.slots s (S.r_slot r)) as [|l ls]; [|reflexivity].
    cbn [option_map]. f_equal. unfold S.push_once. rewrite nix_set. cbv beta zeta.
    cbn [map hd_error option_map]. rewrite key_zline, D.bs_zs. unfold zline. cbn [snd]. rewrite D.bs_zs.
    repeat match goal with X : String.eqb (S.r_slot r) _ = _ |- _ => rewrite X end. reflexivity. }
  split; [exact E|]. split.
  - unfold BC.c_handle. match goal with X : bytes_eqb _ (s2b "connection") = false |- _ => rewrite X end. exact E.
  - unfold S.call_unique. destruct (S.slots s (S.r_slot r)); [|exact I]. apply wf_push_once; assumption.
Qed.

(** [ngx_http_process_connection] and [BridgeConn.c_handle]. *)
Theorem connection_refines s (f : field) r : Wf s -> In r S.headers_in_table -> S.r_handler r = S.PConnection ->
  zs (lower (fst f)) = S.r_key r -> Agrees s f (S.call_connection (S.r_slot r) (zline f) s).
Proof.
  intros W Hr H K. destruct (row_facts r f Hr K) as [N O]. unfold row_ok in O. rewrite H, N in O. cbv zeta in O.
  apply andb_true_iff in O as [O F]. apply String.eqb_eq in F. split.
  - unfold BC.c_handle, S.call_connection. rewrite O. cbn [option_map]. f_equal.
    unfold S.push. cbn [S.slots]. rewrite nix_set, F. cbv beta zeta.
    cbn [String.eqb Ascii.eqb Bool.eqb n_host n_cl n_te n_ctype n_seen nix_of zline snd].
    destruct (SpecConnType.conn_type (zs (snd f) ++ [0%Z])); reflexivity.
  - apply (wf_untracked s _ _ (S.slots s (S.r_slot r) ++ [zline f]) r W Hr); [unfold tracked; rewrite H; reflexivity|reflexivity].
Qed.

(** The rows whose handler the reference reader does not follow. *)
Lemma other_same s (f : field) r : In r S.headers_in_table ->
  S.r_handler r = S.PLine \/ S.r_handler r = S.PUserAgent \/ S.r_handler r = S.PProxyConnection ->
  zs (lower (fst f)) = S.r_key r ->
  BC.c_handle (nix_of s) f = Some (nix_of s) /\ nix_of (S.push s (S.r_slot r) (zline f)) = nix_of s.
Proof.
  intros Hr H K. destruct (row_facts r f Hr K) as [N O]. unfold row_ok in O.
  assert (O' : bytes_eqb (lower (fst f)) (s2b "host") = false /\ existsb (bytes_eqb (lower (fst f))) unique_names = false /\
    bytes_eqb (lower (fst f)) (s2b "connection") = false /\ String.eqb (S.r_slot r) "host" = false /\
    String.eqb (S.r_slot r) "content_length" = false /\ String.eqb (S.r_slot r) "transfer_encoding" = false).
  { destruct H as [H|[H|H]]; rewrite H, N in O; cbv zeta in O; boolsplit O; repeat split; assumption. }
  destruct O' as (O1 & O2 & O3 & O4 & O5 & O6). split.
  - unfold BC.c_handle, handle. cbv zeta. rewrite O3, O1, O2. reflexivity.
  - unfold S.push. rewrite nix_set. cbv beta zeta. rewrite O4, O5, O6. reflexivity.
Qed.

Lemma line_refines s (f : field) r : Wf s -> In r S.headers_in_table ->
  S.r_handler r = S.PLine \/ S.r_handler r = S.PUserAgent -> zs (lower (fst f)) = S.r_key r ->
  Agrees s f (S.call_line (S.r_slot r) (zline f) s).
Proof.
  intros W Hr H K. destruct (other_same s f r Hr) as [E1 E2]; [tauto|exact K|]. split.
  - unfold S.call_line. cbn [option_map]. rewrite E2. exact E1.
  - apply (wf_untracked s _ _ (S.slots s (S.r_slot r) ++ [zline f]) r W Hr); [|reflexivity].
    unfold tracked. destruct H as [-> | ->]; reflexivity.
Qed.

Lemma user_agent_line f l s : S.call_user_agent f l s = S.call_line f l s.
Proof. reflexivity. Qed.

(** [ngx_http_process_proxy_connection], in an HTTP/1 request. *)
Lemma proxy_refines ver s (f : field) r : (ver < 2000)%Z -> Wf s -> In r S.headers_in_table ->
  S.r_handler r = S.PProxyConnection -> zs (lower (fst f)) = S.r_key r ->
  Agrees s f (S.call_proxy_connection ver s).
Proof.
  intros V W Hr H K. assert (E : S.call_proxy_connection ver s = Some s).
  { unfold S.call_proxy_connection. rewrite (proj2 (Z.leb_gt 2000 ver) V). reflexivity. }
  rewrite E. split; [|exact W]. exact (proj1 (other_same s f r Hr (or_intror (or_intror H)) K)).
Qed.

(** [ngx_http_process_host], under its registered contract. *)
Lemma host_refines s (f : field) r : Wf s -> In r S.headers_in_table -> S.r_handler r = S.PHost ->
  zs (lower (fst f)) = S.r_key r -> Agrees s f (S.call_host (zline f) s).
Proof.
  intros W Hr H K. assert (T : tracked r = true) by (unfold tracked; rewrite H; reflexivity).
  destruct (row_facts r f Hr K) as [N O]. unfold row_ok in O. rewrite H, N in O. cbv zeta in O.
  apply andb_true_iff in O as [O F]. apply String.eqb_eq in F.
  pose proof (seen_slot s f r W Hr T K) as Q. pose proof (wf_push_once s f r W Hr T K) as P. rewrite F in Q, P.
  split.
  - unfold BC.c_handle. replace (bytes_eqb (lower (fst f)) (s2b "connection")) with false
      by (apply eqb_iff in O; rewrite O; reflexivity).
    unfold handle. cbv zeta. rewrite O, Q. unfold S.call_host.
    destruct (S.slots s "host") as [|l ls]; [|reflexivity]. cbn [orb].
    rewrite BridgeHost.validate_host_bridge. unfold zline at 1. cbn [snd].
    destruct (SpecHost.host_model (zs (snd f))) as [h|] ; [|reflexivity].
    cbn [negb option_map]. f_equal.
    unfold S.push_once. rewrite nix_set. cbv beta zeta. cbn [String.eqb Ascii.eqb Bool.eqb map hd_error option_map].
    rewrite key_zline, D.bs_zs. unfold zline. cbn [snd]. rewrite D.bs_zs. reflexivity.
  - unfold S.call_host. destruct (S.slots s "host"); [|exact I].
    destruct (SpecHost.host_model (snd (zline f))); [exact P|exact I].
Qed.

(** ** IV26: dispatch *)

(** A name with no row: the reference reader keeps its state. *)
Lemma no_row on s (f : field) : S.lookup on (zs (lower (fst f))) = None -> BC.c_handle (nix_of s) f = Some (nix_of s).
Proof.
  intros H.
  assert (A : forall u, In u (s2b "host" :: s2b "connection" :: unique_names) -> bytes_eqb (lower (fst f)) u = false).
  { intros u Hu. apply not_true_is_false. intros E. apply eqb_iff in E. rewrite E in H. exact (special_rows on u Hu H). }
  unfold BC.c_handle, handle. cbv zeta.
  rewrite (A (s2b "connection")) by (right; left; reflexivity).
  rewrite (A (s2b "host")) by (left; reflexivity).
  replace (existsb (bytes_eqb (lower (fst f))) unique_names) with false; [reflexivity|].
  symmetry. apply not_true_is_false. intros E. apply existsb_exists in E as (u & Hu & E).
  rewrite (A u) in E; [discriminate E|right; right; exact Hu].
Qed.

(** ** The contracts of the program side *)

(** What is assumed of the calls and of the lookup, at a build [on].
    Proxy-Connection: at versions below 2000, all the request-line parser
    writes ([IVNgxClose.version_range]). *)
Record HandlerContracts (on : S.guard -> bool) (Call : S.CallR) (Disp : S.DispR) : Prop := mkHC {
  hc_unique : S.UniqueC Call;
  hc_connection : S.ConnectionC Call;
  hc_line : S.LineC Call;
  hc_host : S.HostC Call;
  hc_user_agent : S.UserAgentC Call;
  hc_proxy_connection : S.ProxyConnectionC Call;
  hc_dispatch : S.DispatchC on Disp }.

Section Chain.
  Variable on : S.guard -> bool.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Hypothesis HC : HandlerContracts on Call Disp.

  (** One line: looked up and handled. *)
  Theorem call_refines s f o : Wf s -> S.Handle1 Call Disp (zline f) s o -> Agrees s f o.
  Proof.
    intros W (x & Hx & H). apply (hc_dispatch _ _ _ HC) in Hx. rewrite key_zline in Hx.
    destruct x as [[h sl]|]; [|subst o; split; [exact (no_row on s f (eq_sym Hx))|exact W]].
    symmetry in Hx. apply S.lookup_some in Hx as (r & Hr & K & E). apply S.rows_in in Hr.
    injection E as -> ->. destruct (S.r_handler r) eqn:HH.
    - rewrite (hc_host _ _ _ HC _ _ _ _ H). exact (host_refines s f r W Hr HH K).
    - rewrite (hc_connection _ _ _ HC _ _ _ _ H). exact (connection_refines s f r W Hr HH K).
    - destruct (hc_proxy_connection _ _ _ HC _ _ _ _ H) as (ver & Hver & ->).
      exact (proxy_refines ver s f r Hver W Hr HH K).
    - rewrite (hc_unique _ _ _ HC _ _ _ _ H). exact (proj2 (unique_refines s f r W Hr HH K)).
    - rewrite (hc_user_agent _ _ _ HC _ _ _ _ H). rewrite user_agent_line. exact (line_refines s f r W Hr (or_intror HH) K).
    - rewrite (hc_line _ _ _ HC _ _ _ _ H). exact (line_refines s f r W Hr (or_introl HH) K).
  Qed.

  (** IV27, IV28: the loop. *)
  Theorem lines_refine fs : forall s o, Wf s -> S.Lines Call Disp (map zline fs) s o ->
    BC.c_handle_all (nix_of s) fs = option_map nix_of o /\ match o with Some s' => Wf s' | None => True end.
  Proof.
    induction fs as [|f fs IH]; intros s o W H; inversion H; subst; cbn [BC.c_handle_all].
    - split; [reflexivity|exact W].
    - match goal with X : S.Handle1 _ _ _ _ _ |- _ => destruct (call_refines s f _ W X) as [E _] end.
      rewrite E. split; [reflexivity|exact I].
    - match goal with X : S.Handle1 _ _ _ _ _ |- _ => destruct (call_refines s f _ W X) as [E W'] end.
      rewrite E. cbn [option_map]. apply IH; assumption.
  Qed.
End Chain.

(** ** IV28, IV29: [HandR] *)

(** ProgramHandleAll: the loop from the state of a new request (all
    fields NULL, [connection_type] 0), read through [nix_of]. *)
Definition HandP (Call : S.CallR) (Disp : S.DispR) (fs : list field) (o : option nix) : Prop :=
  exists o', S.Lines Call Disp (map zline fs) S.hst0 o' /\ o = option_map nix_of o'.

Theorem hand_contract on Call Disp : HandlerContracts on Call Disp ->
  forall fs o, HandP Call Disp fs o -> o = D.t_handle fs.
Proof.
  intros HC fs o (o' & H & ->). symmetry. exact (proj1 (lines_refine on Call Disp HC fs S.hst0 o' wf0 H)).
Qed.

(** After an accepted list, the fields say which names were seen. *)
Theorem hand_state on Call Disp fs s' : HandlerContracts on Call Disp ->
  S.Lines Call Disp (map zline fs) S.hst0 (Some s') -> Wf s'.
Proof. intros HC H. exact (proj2 (lines_refine on Call Disp HC fs S.hst0 _ wf0 H)). Qed.

(** IV29: the five local contracts, with the handlers' [HandR] and the
    keep-alive decision's [CloseR]. *)
Theorem local_contracts_h on Call Disp KR HostR PrhR TgtR :
  HandlerContracts on Call Disp -> IVNgxClose.KeepaliveOf KR ->
  (forall s st b, HostR s st b -> b = D.c_host_ok s st) ->
  (forall i o, PrhR i o -> o = IVNgxClose.P.spec_process_request_header i) ->
  (forall s t, TgtR s t -> t = D.t_target s) ->
  PCNgxDecide.LocalContracts HostR (HandP Call Disp) PrhR TgtR (IVNgxClose.CloseK KR).
Proof.
  intros HC HK Lh Lp Lt.
  exact (IVNgxClose.local_contracts_k KR HK HostR (HandP Call Disp) PrhR TgtR Lh (hand_contract on Call Disp HC) Lp Lt).
Qed.

(** ** IV30: not empty *)

Definition gCall (ver : Z) : S.CallR := fun h f l s o => o = S.call_fun ver h f l s.
Definition gDisp (T : SpecHash.table S.target) : S.DispR :=
  fun k x => x = SpecHash.hash_find S.target T (SpecHash.ngx_hash_val k) k.

(** IV26: the lookup in a running table that holds the static rows. *)
Theorem dispatch_refines on T : S.RunTable on T -> S.DispatchC on (gDisp T).
Proof. intros R k x ->. exact (S.dispatch_static on T k R). Qed.

(** The function models meet the contracts, with any table
    [ngx_hash_init] could build. *)
Theorem g_contracts on ver T : (ver < 2000)%Z -> S.RunTable on T -> HandlerContracts on (gCall ver) (gDisp T).
Proof.
  intros V R. split; try (intros f l s o H; exact H). { intros f l s o H. exists ver. split; [exact V|exact H]. }
  exact (dispatch_refines on T R).
Qed.

(** Where the calls answer, so does the loop, on every list of lines
    ([J]: a property of the state the calls keep). *)
Theorem handp_total Call Disp (J : S.hst -> Prop) :
  (forall h f l s, J s -> exists o, Call h f (zline l) s o /\ match o with Some s' => J s' | None => True end) ->
  (forall k, exists x, Disp k x) -> J S.hst0 -> forall fs, exists o, HandP Call Disp fs o.
Proof.
  intros A B J0 fs.
  destruct (S.lines_total Call Disp (fun l => exists f, l = zline f) J) with (ls := map zline fs) (s := S.hst0) as [o H].
  - intros h f l s [l' ->] Js. exact (A h f l' s Js).
  - exact B.
  - apply Forall_forall. intros l Hl. apply in_map_iff in Hl as (f & <- & _). exists f. reflexivity.
  - exact J0.
  - exists (option_map nix_of o), o. split; [exact H|reflexivity].
Qed.

Definition no_mod (_ : S.guard) : bool := false.
Definition gHand : list field -> option nix -> Prop := HandP (gCall 1001) (gDisp (S.one_bucket no_mod)).

(** At the models the relation is the graph of [t_handle]. *)
Theorem ghand_graph fs o : gHand fs o <-> o = D.t_handle fs.
Proof.
  pose proof (g_contracts no_mod 1001 _ eq_refl (S.run_table_exists no_mod)) as HC. split.
  - exact (hand_contract no_mod _ _ HC fs o).
  - intros ->. destruct (handp_total (gCall 1001) (gDisp (S.one_bucket no_mod)) (fun _ => True)) with (fs := fs) as [o H].
    + intros h f l s _. eexists. split; [reflexivity|]. destruct (S.call_fun _ _ _ _ _); exact I.
    + intros. eexists. reflexivity.
    + exact I.
    + rewrite <- (hand_contract no_mod _ _ HC fs o H). exact H.
Qed.

(** Each kind of answer: a stored request with a Connection type, a
    duplicate unique line, a duplicate Host, an invalid Host, and an
    unknown name and a repeated plain one that change nothing. *)
Example hand_accepts : gHand [(s2b "HoSt", s2b "a"); (s2b "Content-Length", s2b "3"); (s2b "Connection", s2b "x, Close")]
  (Some (mkNix (Some (s2b "a")) (Some (s2b "3")) None 1 [s2b "content-length"; s2b "host"])).
Proof. apply ghand_graph. vm_compute. reflexivity. Qed.
Example hand_dup_unique : gHand [(s2b "Transfer-Encoding", s2b "chunked"); (s2b "TRANSFER-encoding", s2b "chunked")] None.
Proof. apply ghand_graph. vm_compute. reflexivity. Qed.
Example hand_dup_host : gHand [(s2b "Host", s2b "a"); (s2b "host", s2b "a")] None.
Proof. apply ghand_graph. vm_compute. reflexivity. Qed.
Example hand_bad_host : gHand [(s2b "Host", s2b "a/b")] None.
Proof. apply ghand_graph. vm_compute. reflexivity. Qed.
Example hand_others : gHand [(s2b "Cookie", s2b "a"); (s2b "cookie", s2b "b"); (s2b "X-Any", s2b "c")] (Some nix0).
Proof. apply ghand_graph. vm_compute. reflexivity. Qed.
