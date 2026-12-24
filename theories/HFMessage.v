(** * HF-II-B, the abstract message (HF57, RFC 9110 §6)

    Control data, header table, content, trailer table.  A message of any
    version stands for one of these; what the version adds about its own
    connection is left out of the comparison ([Means]).

    - [sent_reads]: what the client sends, read by the server, means what
      the client means;
    - [one_message]: a request in the form for an origin server, in the
      form for a proxy, and as the parts HTTP/2 and HTTP/3 carry, is one
      message;
    - [forward_means]: what a proxy keeps of it;
    - [close_delimited], [length_incomplete]: completeness (§6.1);
    - [head_or_get]: a response is read with its request in hand (§6). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Response H1Ser RSer Proxy Conditional Range Cache Origin Server ClientReq SenderRules HFStatus
  HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFClient HFUri HFResource HFOrigin HFTargetUri HFAuthority HFSyntax HFProxy HFReceive HFRelay HFField HFRouted HFTurn HFExact.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Messages (§6, §6.2)

    The target is the URI the request is for; how the version spells it
    is not kept.  The reason phrase has no meaning (§15.1). *)
Inductive control := CtReq (m : bytes) (u : uref) | CtResp (st : nat).
Record message := mkMsg { ms_control : control; ms_version : nat * nat; ms_headers : list field; ms_content : bytes; ms_trailers : list field }.

Definition request_msg (cx : inbound) (q : request) : option message :=
  option_map (fun u => mkMsg (CtReq (req_method q) u) (req_version q) (req_fields q) (req_body q) (req_trailers q)) (target_of cx q).
Definition response_msg (r : response) : message := mkMsg (CtResp (rsp_status r)) (rsp_version r) (rsp_fields r) (rsp_body r) (rsp_trailers r).

(** Fields about one connection or one way of framing, and Host, which
    says again what the target says. *)
Definition wire_names : list bytes := [s_host; s_connection; s_keep_alive_n; s_proxy_connection; s_te_n; s_transfer_encoding; s_upgrade; s_content_length].
Definition SameControl (a b : control) : Prop :=
  match a, b with CtReq m u, CtReq m' v => m = m' /\ SameTarget m u v | CtResp x, CtResp y => x = y | _, _ => False end.
Definition SameValues (fs gs : list field) (n : bytes) : Prop := field_values n fs = field_values n gs.
(** The same but for the version and the fields above.  Values are compared
    octet for octet: whether white space inside one matters is for the
    definition of the field, and in a quoted string it does.  Where a
    grammar lets it vary, the readers of [HFSyntax] give one meaning
    ([recv_reads], [respaced], [bad_white_space]); a folded line is undone by
    the reader of HTTP/1.1 ([Spec.Fields]) before there is a message. *)
Record Means (a b : message) : Prop := mkMeans {
  mn_control : SameControl (ms_control a) (ms_control b);
  mn_headers : forall n, ~ In n wire_names -> SameValues (ms_headers a) (ms_headers b) n;
  mn_content : ms_content a = ms_content b;
  mn_trailers : forall n, SameValues (ms_trailers a) (ms_trailers b) n
}.
Lemma same_target_sym m u v : SameTarget m u v -> SameTarget m v u.
Proof. intros [(i & A & B) C]. split; [exists i; auto|congruence]. Qed.
Theorem means_sym a b : Means a b -> Means b a.
Proof.
  intros [C H B T]. constructor; [|intros n N; symmetry; exact (H n N)|congruence|intros n; symmetry; apply T].
  destruct (ms_control a), (ms_control b); cbn in *; try contradiction; [|congruence]. destruct C as [-> C]. split; [reflexivity|exact (same_target_sym _ _ _ C)].
Qed.
Theorem means_trans a b c : Means a b -> Means b c -> Means a c.
Proof.
  intros [C H B T] [C' H' B' T']. constructor; [|intros n N; exact (eq_trans (H n N) (H' n N))|congruence|intros n; exact (eq_trans (T n) (T' n))].
  destruct (ms_control a), (ms_control b), (ms_control c); cbn in *; try contradiction; [|congruence]. destruct C as [-> C], C' as [-> C']. split; [reflexivity|exact (same_target_trans _ _ _ _ C C')].
Qed.

(** ** Requests *)

(** The message a client means that sends [q] for the URI [u]. *)
Definition meant_msg (w : bool) (u : uref) (q : request) : message :=
  mkMsg (CtReq (req_method q) (meant w (req_method q) u)) (req_version q) (req_fields q) (req_body q) (req_trailers q).
Lemma read_means d w u cx q : Sends d w u q -> (d = ToOrigin -> SchemeOf cx u) -> exists a, request_msg cx q = Some a /\ Means (meant_msg w u q) a.
Proof.
  intros S C. destruct (target_kept _ _ _ _ cx S C) as (v & T & E & _). unfold request_msg. rewrite T. eexists. split; [reflexivity|].
  constructor; cbn [meant_msg ms_control ms_headers ms_content ms_trailers]; [split; [reflexivity|exact E]|reflexivity..].
Qed.
(** What the server reads from the octets the client wrote. *)
Theorem sent_reads p w u cx q q' : Sends ToOrigin w u q -> ser_ok q = true -> Reads p q q' -> SchemeOf cx u -> exists a, request_msg cx q' = Some a /\ Means (meant_msg w u q) a.
Proof. intros S O R C. rewrite (read_exact p q q' O R). exact (read_means _ _ _ _ _ S (fun _ => C)). Qed.
(** And the client from those of the server: the same message. *)
Theorem answers_read rp q ws seen : server_ok q ws = true -> Sees rp q ws seen -> map response_msg seen = map response_msg ws.
Proof. intros K V. rewrite (sees_exact rp q q ws seen (req_sim_refl q) K V). reflexivity. Qed.

(** On one channel ([HFRouted.TripOn]): the server read the request of the
    client, the client the responses of the server, octet for octet. *)
Theorem channel_exact {St Addr Cert Id : Type} (A : app St) (L : local) (net : Id -> link) (k : Id) (W : world Addr Cert) (sv : server (Addr := Addr) (Cert := Cert)) ag st lv c p rp s w u o q q' v ls s' r seen :
  TripOn A L net k W sv ag st lv c p rp s w u o q q' v ls s' r seen -> q' = q /\ exists wr, Writes r wr /\ seen = ls ++ [wr] /\ ln_down (net k) = concat (map rser seen).
Proof.
  intros [[_ _ _ _ C _ U R _] _ (wr & Wr & K & D) CR]. pose proof (client_ok_ser _ (proj1 C)) as O. rewrite U in R.
  destruct (server_reads_sim _ _ _ O R) as [RD SM]. pose proof (read_exact p q q' O RD) as ->. split; [reflexivity|]. exists wr. split; [exact Wr|]. rewrite D in CR |- *.
  assert (E : seen = ls ++ [wr]).
  { pose proof (Forall2_length (client_reads_sim _ _ _ _ _ SM K CR)) as LN. destruct (CR true) as (e & X).
    apply (exchange_exact rp true (offers_upgrade q) (req_method q) (ls ++ [wr])) with (y := []) (y' := []) (c := e); [|rewrite app_nil_r; exact X|symmetry; exact LN].
    unfold server_ok in K. rewrite !andb_true_iff in K. destruct K as [[_ Hall] _]. apply forallb_forall. intros x I. apply one_ok_rser. exact (proj1 (forallb_forall _ _) Hall x I). }
  rewrite E. split; reflexivity.
Qed.

(** Two values that differ only in the number of spaces in a quoted
    string are two values. *)
Example spaces_count : let m v := mkMsg (CtResp 200) (1, 1) [(B "Example", v)] [] [] in
  ~ Means (m (B """a  b""")) (m (B """a b""")) /\ read_quoted (B """a  b""") <> read_quoted (B """a b""") /\ sq (B """a  b""") = sq (B """a b""").
Proof.
  cbv zeta. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
  intros [_ H _ _]. assert (N : ~ In (B "example") wire_names) by (intros I; apply mem_In in I; vm_compute in I; discriminate I). specialize (H _ N). vm_compute in H. discriminate H.
Qed.

(** *** The parts HTTP/2 and HTTP/3 carry (§6.2)

    ":method", ":scheme", ":authority" and ":path" for the control data,
    no field about the connection.  How they are encoded is for those
    versions. *)
Record parts := mkParts { pt_method : bytes; pt_scheme : bytes; pt_authority : bytes; pt_path : bytes; pt_fields : list field; pt_content : bytes; pt_trailers : list field }.
Definition pt_target (p : parts) : uref :=
  if bytes_eqb (pt_path p) [x2a] then mkRef (Some (pt_scheme p)) (Some (pt_authority p)) [] None None
  else let '(x, y) := cut x3f (pt_path p) in mkRef (Some (pt_scheme p)) (Some (pt_authority p)) x y None.
Definition parts_msg (v : nat * nat) (p : parts) : message := mkMsg (CtReq (pt_method p) (pt_target p)) v (pt_fields p) (pt_content p) (pt_trailers p).
Definition no_wire (fs : list field) : list field := filter (fun f => negb (mem (lower (fst f)) wire_names)) fs.
Lemma no_wire_values fs n : ~ In n wire_names -> field_values n (no_wire fs) = field_values n fs.
Proof.
  intros N. unfold field_values, no_wire. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter]. destruct (mem (lower (fst f)) wire_names) eqn:M; cbn [negb filter];
    destruct (bytes_eqb (lower (fst f)) n) eqn:E; cbn [map]; rewrite ?IH; try reflexivity. apply bytes_eqb_eq in E. subst n. exfalso. exact (N (proj1 (mem_In _ _) M)).
Qed.
Theorem no_wire_gone fs n : In n wire_names -> field_values n (no_wire fs) = [].
Proof.
  intros I. unfold field_values, no_wire. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter]. destruct (mem (lower (fst f)) wire_names) eqn:M; cbn [negb filter]; [exact IH|].
  destruct (bytes_eqb (lower (fst f)) n) eqn:E; [|exact IH]. apply bytes_eqb_eq in E. subst n. apply mem_In in I. congruence.
Qed.
(** The parts of an HTTP/1.1 request to an origin server. *)
Definition to_parts (sc : scheme) (q : request) : parts :=
  mkParts (req_method q) (scheme_name sc) (host_field q) (req_target q) (no_wire (req_fields q)) (req_body q) (req_trailers q).
Theorem parts_target w u cx q : Sends ToOrigin w u q -> target_of cx q = Some (pt_target (to_parts (in_scheme cx) q)).
Proof.
  intros [(ui & H) (s & hp & S & HP & T & HF) NC].
  assert (NCb : bytes_eqb (req_method q) s_CONNECT = false) by (apply not_true_iff_false; intros E; apply bytes_eqb_eq in E; exact (NC E)).
  assert (HE : host_field q = hp) by (unfold host_field; rewrite HF; reflexivity).
  assert (NA : named_auth cx hp = Some hp) by (unfold named_auth; pose proof (host_port_host ui u hp H HP); destruct (Spec.host_of hp); [congruence|reflexivity]).
  unfold pt_target. cbn [to_parts pt_path pt_scheme pt_authority]. rewrite HE. unfold target_of, form_of. rewrite NCb, HE, NA. destruct (bytes_eqb (req_target q) [x2a]) eqn:A; [reflexivity|].
  assert (R : exists r, req_target q = x2f :: r).
  { rewrite T in A |- *. unfold request_target in *. rewrite NCb in *. match goal with |- context [if ?b then _ else _] => destruct b end; [discriminate A|]. destruct (path_first ui u H) as (r & FS). rewrite path_query_pre, FS. eexists. reflexivity. }
  destruct R as (r & ->). change (byte_eqb x2f x2f) with true. cbv iota. destruct (cut x3f (x2f :: r)). reflexivity.
Qed.

(** One request, three spellings.  [q0] goes to the origin server, [q1]
    to a proxy, the parts over any version [v]. *)
Theorem one_message w u cx cx' v q0 q1 : Sends ToOrigin w u q0 -> Sends ToProxy w u q1 -> SchemeOf cx u ->
  req_method q0 = req_method q1 -> (forall n, ~ In n wire_names -> field_values n (req_fields q0) = field_values n (req_fields q1)) ->
  req_body q0 = req_body q1 -> req_trailers q0 = req_trailers q1 ->
  exists a b, request_msg cx q0 = Some a /\ request_msg cx' q1 = Some b /\ Means a b /\ Means a (parts_msg v (to_parts (in_scheme cx) q0)).
Proof.
  intros S0 S1 C M F B T. destruct (read_means _ _ _ cx _ S0 (fun _ => C)) as (a & A & MA).
  destruct (read_means _ _ _ cx' _ S1 ltac:(discriminate)) as (b & A' & MB). exists a, b. split; [exact A|]. split; [exact A'|]. split.
  - apply (means_trans _ (meant_msg w u q0)); [exact (means_sym _ _ MA)|]. destruct MB as [X1 X2 X3 X4]. constructor; cbn [meant_msg ms_control ms_headers ms_content ms_trailers] in *.
    + rewrite M. exact X1.
    + intros n N. unfold SameValues. rewrite (F n N). exact (X2 n N).
    + congruence.
    + rewrite T. exact X4.
  - unfold request_msg in A. rewrite (parts_target w u cx q0 S0) in A. injection A as <-. destruct MA as [X1 _ _ _]. constructor; cbn in *.
    + split; [reflexivity|]. exact (same_target_trans _ _ _ _ (same_target_sym _ _ _ (proj2 X1)) (proj2 X1)).
    + intros n N. unfold SameValues. rewrite (no_wire_values _ _ N). reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

(** ** Through a proxy (§6.2, §7.7)

    The next recipient finds the same method, target and content, and the
    fields for every recipient; the version is the proxy's own. *)
Theorem forward_means p lv px w u cx q q1 q2 a : FwdReq lv px q q1 -> Sends ToProxy w u q -> px_next px (req_target q) = false -> ser_ok q1 = true -> Reads p q1 q2 -> SchemeOf cx u ->
  a = meant_msg w u q -> exists b, request_msg cx q2 = Some b /\ SameControl (ms_control a) (ms_control b) /\ ms_version b = (1, 1) /\
    (forall n, EndToEnd px remade_req (conn_options (req_fields q)) n -> SameValues (ms_headers a) (ms_headers b) n) /\
    (px_transforms px = false -> ms_content a = ms_content b) /\
    (forall n, px_blocks px n = false -> field_values n (ms_trailers b) = [] \/ SameValues (ms_trailers a) (ms_trailers b) n).
Proof.
  intros F S N O R C ->. rewrite (read_exact p q1 q2 O R). assert (K : Hops [px] q q1) by (eapply Hp_cons; [exact F| |constructor]; apply req_sim_refl).
  destruct (chain_target cx [px] w u q q1 q1 S N K (req_sim_refl q1) C) as (v & T & E & _).
  unfold request_msg. rewrite T. eexists. split; [reflexivity|]. cbn [meant_msg ms_control ms_version ms_headers ms_content ms_trailers].
  split; [split; [symmetry; exact (fq_method _ _ _ _ F)|exact E]|]. split; [exact (fq_version _ _ _ _ F)|].
  split; [intros n EE; symmetry; exact (fq_fields _ _ _ _ F n EE)|].
  split; [intros X; symmetry; exact (fq_body _ _ _ _ F X)|]. intros n X. destruct (fq_trailers _ _ _ _ F n X) as [Z|[Z _]]; [left; exact Z|right; symmetry; exact Z].
Qed.

(** ** Completeness (§6.1)

    With explicit framing, all it announces has arrived; without, the
    connection was closed, and not by a transport error. *)
Inductive arrival := Framed_by (missing : nat) | Until_close (closed failed : bool).
Definition complete (a : arrival) : bool := match a with Framed_by k => k =? 0 | Until_close c f => c && negb f end.
Definition close_only (m : bytes) (st : nat) (fs : list field) : Prop :=
  tunnel m st = false /\ no_body m st = false /\ field_values s_transfer_encoding fs = [] /\ field_values s_content_length fs = [].
(** The reader of HTTP/1.1 takes the close for the end of the message
    only when it was no error. *)
Theorem close_delimited p m st minor fs x closed failed : close_only m st fs ->
  (complete (Until_close closed failed) = true <-> exists b tr c y, RBody p (closed && negb failed) m st minor fs x b tr y c) /\
  forall b tr c y, RBody p (closed && negb failed) m st minor fs x b tr y c -> b = x /\ c = CClose.
Proof.
  intros (T & N & TE & CL). cbn [complete]. split; [split|].
  - intros H. rewrite H. exists x, [], CClose, []. apply RB_eof; auto.
  - intros (b & tr & c & y & R). inversion R; subst; try congruence. destruct H1; contradiction.
  - intros b tr c y R. inversion R; subst; try congruence; auto. destruct H1; contradiction.
Qed.
(** Content shorter than a Content-Length is never complete, closed or
    not. *)
Theorem length_incomplete p eof m st minor fs x v : tunnel m st = false -> no_body m st = false -> field_values s_transfer_encoding fs = [] ->
  In v (cl_elems (field_values s_content_length fs)) -> complete (Framed_by (decimal_value v - length x)) = false ->
  ~ exists b tr c y, RBody p eof m st minor fs x b tr y c.
Proof.
  intros T N TE I K (b & tr & c & y & R). cbn [complete] in K. apply Nat.eqb_neq in K. inversion R; subst; try congruence.
  - match goal with X : TeClose _ _ _ |- _ => destruct X; contradiction end.
  - match goal with X : field_values s_content_length fs = [] |- _ => rewrite X in I; destruct I end.
  - match goal with X : Body _ _ _ _ _ _ _ _ |- _ => inversion X; subst; try congruence end.
    + match goal with X : Forall (fun e => decimal_value e = _) _ |- _ => rewrite Forall_forall in X; specialize (X v I) end. rewrite length_app in K. lia.
    + match goal with X : field_values s_content_length fs = [] |- _ => rewrite X in I; destruct I end.
Qed.

(** ** The request is needed to read the response (§6)

    The same octets after a response to HEAD and after one to GET. *)
Example head_or_get : let x := B "HTTP/1.1 200 OK" ++ [CR; LF] ++ B "Content-Length: 2" ++ [CR; LF; CR; LF] ++ B "hi" in
  (exists r c, resp_exec rstrict false 100 s_HEAD x = Ok (r, c) (B "hi") /\ rsp_body r = []) /\
  (exists r c, resp_exec rstrict false 100 s_GET x = Ok (r, c) [] /\ rsp_body r = B "hi").
Proof. cbv zeta. split; eexists; eexists; split; vm_compute; reflexivity. Qed.
