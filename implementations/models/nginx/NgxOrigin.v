(** * DELTA04: nginx 1.31.10 as an origin

    [NgxSide] with a handler that makes a response of its own, whole at
    once, by the method of the request that the object holds: a file, a
    "return", an error page.  The response is any that nginx's header filter
    writes with a length ([resp_ok]); no field that is outside of the filter
    is left out, whatever a proxy in front would do with it.

    The state, the initial state, the steps, the port and the facts are all
    here or in [NgxSide]; nothing of the client is ([nginx_origin]).

    A 204 or a 304 has no length and no body (DELTA49): ngx_http_header_filter
    sets [r->header_only] for them, and ngx_http_not_modified_header_filter
    clears the length; [unmodified] is what that filter does to a response.

    That each other response has a length is a condition on the handlers: it
    is so for the static files, "return" and the error pages, and not with a
    filter that changes the body (gzip, ssi, sub).

    The length is a number of the C code ([counted], DELTA-O13-D): the handlers
    keep it in [headers_out.content_length_n], an [off_t], and the header filter
    writes a line from it only if it is not negative.  So no response of this
    origin says a length of 2^63 or more, and [OAnswer] gives none.

    Outside: chunked responses, responses that end with the connection.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvNgxBridge Require Import IVNgxCaller.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The response *)
Record resp := Resp { r_code : nat; r_why : bytes; r_pre : list field; r_mid : list field; r_keep : bool; r_post : list field; r_body : bytes }.
Definition n_length : bytes := [x43; x6f; x6e; x74; x65; x6e; x74; x2d; x4c; x65; x6e; x67; x74; x68].
Definition n_connection : bytes := [x43; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e].
Definition v_keep : bytes := [x6b; x65; x65; x70; x2d; x61; x6c; x69; x76; x65].
Definition v_close : bytes := [x63; x6c; x6f; x73; x65].
Definition no_body (c : nat) : bool := (c =? 204) || (c =? 304).
Definition len_field (r : resp) : list field := if no_body (r_code r) then [] else [(n_length, dec (length (r_body r)))].
(** ngx_http_header_filter: the places are those of Content-Length and Connection. *)
Definition resp_fields (r : resp) : list field :=
  r_pre r ++ len_field r ++ r_mid r ++ [(n_connection, if r_keep r then v_keep else v_close)] ++ r_post r.
Definition resp_body (m : bytes) (r : resp) : bytes := if bytes_eqb m s_HEAD || no_body (r_code r) then [] else r_body r.
Definition resp_text (m : bytes) (r : resp) : bytes := msg_text (r_code r) (r_why r) (resp_fields r) (resp_body m r).
(** A field that the filter does not write itself. *)
Definition other_field (f : field) : bool :=
  field_ok f && negb (bytes_eqb (lower (fst f)) s_content_length) && negb (bytes_eqb (lower (fst f)) s_transfer_encoding) && negb (bytes_eqb (lower (fst f)) s_connection).
Record resp_ok (r : resp) : Prop := mkRespOk {
  ro_code : 200 <= r_code r < 600; ro_some : no_body (r_code r) = true -> r_body r = []; ro_why : reason_good (r_why r) = true;
  ro_pre : forallb other_field (r_pre r) = true; ro_mid : forallb other_field (r_mid r) = true; ro_post : forallb other_field (r_post r) = true }.

(** The length can be held in [headers_out.content_length_n], a signed number
    of 64 bits. *)
Definition counted (r : resp) : Prop := (Z.of_nat (length (r_body r)) < 2 ^ 63)%Z.

(** ngx_http_not_modified_header_filter: the 304 for a response that would
    have been [r].  Content-Type, Accept-Ranges and Content-Encoding go, the
    other fields and the decision on the connection stay. *)
Definition s_content_type : bytes := [x63; x6f; x6e; x74; x65; x6e; x74; x2d; x74; x79; x70; x65].
Definition s_accept_ranges : bytes := [x61; x63; x63; x65; x70; x74; x2d; x72; x61; x6e; x67; x65; x73].
Definition s_content_encoding : bytes := [x63; x6f; x6e; x74; x65; x6e; x74; x2d; x65; x6e; x63; x6f; x64; x69; x6e; x67].
Definition cleared (n : bytes) : Prop := n = s_content_type \/ n = s_accept_ranges \/ n = s_content_encoding.
Definition stays (f : field) : bool := negb (bytes_eqb (lower (fst f)) s_content_type || bytes_eqb (lower (fst f)) s_accept_ranges || bytes_eqb (lower (fst f)) s_content_encoding).
Definition s_unmodified : bytes := [x4e; x6f; x74; x20; x4d; x6f; x64; x69; x66; x69; x65; x64].
Definition unmodified (r : resp) : resp := Resp 304 s_unmodified (filter stays (r_pre r)) (filter stays (r_mid r)) (r_keep r) (filter stays (r_post r)) [].
Lemma filter_all {T : Type} (p q : T -> bool) l : forallb p l = true -> forallb p (filter q l) = true.
Proof. rewrite !forallb_forall. intros H x I. apply filter_In in I. apply H, I. Qed.
Theorem unmodified_ok r : resp_ok r -> resp_ok (unmodified r).
Proof. intros [_ _ _ A B C]. split; cbn [unmodified r_code r_why r_pre r_mid r_post r_body]; [lia|reflexivity|reflexivity|apply filter_all; assumption..]. Qed.
(** No body whatever the method, no length, none of the cleared fields; the
    decision on the connection is that of [r]. *)
Theorem unmodified_text m r : resp_ok r -> resp_body m (unmodified r) = [] /\ r_keep (unmodified r) = r_keep r /\
  Forall (fun f => lower (fst f) <> s_content_length /\ lower (fst f) <> s_transfer_encoding /\ ~ cleared (lower (fst f))) (resp_fields (unmodified r)).
Proof.
  intros [_ _ _ A B C]. split; [unfold resp_body; cbn; rewrite orb_true_r; reflexivity|]. split; [reflexivity|]. unfold resp_fields, len_field. cbn [unmodified r_code r_pre r_mid r_keep r_post no_body Nat.eqb orb].
  assert (G : forall l, forallb other_field l = true -> Forall (fun f => lower (fst f) <> s_content_length /\ lower (fst f) <> s_transfer_encoding /\ ~ cleared (lower (fst f))) (filter stays l)).
  { intros l H. rewrite forallb_forall in H. apply Forall_forall. intros f I. apply filter_In in I as (I & S). specialize (H f I). unfold other_field in H. unfold stays in S. rewrite !andb_true_iff, !negb_true_iff in H. rewrite negb_true_iff, !orb_false_iff in S.
    assert (N : forall a b, bytes_eqb a b = false -> a <> b) by (intros a b E ->; rewrite (proj2 (bytes_eqb_eq b b) eq_refl) in E; discriminate E). unfold cleared. destruct H as (((_ & H1) & H2) & _). destruct S as ((S1 & S2) & S3). apply N in H1, H2, S1, S2, S3. tauto. }
  cbn [app]. apply Forall_app. split; [exact (G _ A)|]. apply Forall_app. split; [exact (G _ B)|]. constructor; [|exact (G _ C)]. unfold cleared. destruct (r_keep r); vm_compute; intuition discriminate.
Qed.

(** ** The role *)
Definition holds (s : st) (f : obj -> Prop) : Prop := exists o, s_cur s = Some o /\ f o.
Inductive origin_step (cd : code) (s s' : st) : Prop :=
| OSide : side cd s s' -> origin_step cd s s'
| OAnswer h b m r : answer h b false s s' -> resp_ok r -> h ++ b = resp_text m r ->
    holds s (fun o => Meth (o_c o) m /\ r_keep r = o_keep o /\ (o_left o = false -> whole (o_c o))) -> counted r -> origin_step cd s s'.
Inductive origin_run (cd : code) : st -> Prop :=
| OR0 : origin_run cd s0
| ORS s s' : origin_run cd s -> origin_step cd s s' -> origin_run cd s'.
Definition nginx_origin (cd : code) : origin := Origin st (fun s => s = s0) (origin_step cd) down_port.

(** ** What holds of it *)
Theorem origin_grows cd : Grows (origin_step cd) (ngx_says (cd_mem cd)).
Proof. intros s s' f [S|h b m r S _ _ _]; [exact (side_grows _ _ _ _ S)|exact (answer_grows _ _ _ _ _ _ _ S)]. Qed.
(** The octets on the connection are a front part of the texts of the
    responses, in the order in which they were given. *)
Theorem origin_text cd s : origin_run cd s -> texts (s_resp s) = s_wire s ++ waits s.
Proof.
  intros R. enough (Text s) by apply H. induction R as [|s s' _ IH [S|h b m r S _ _ _]]; [exact text0|exact (side_text _ _ _ S IH)|exact (answer_text _ _ _ _ _ S IH)].
Qed.
(** Nothing is left open: in this role a response is given whole. *)
Theorem origin_whole cd s : origin_run cd s -> Forall (fun e => e_upto e = Whole) (s_resp s) /\ forall o, s_cur s = Some o -> o_more o = false.
Proof.
  induction 1 as [|s s' _ (A & B) [S|h b m r S _ _ _]]; [split; [constructor|discriminate]| |].
  - destruct S; cbn [s_resp s_cur] in *; (split; [try exact A|try exact B; intros o0 [= <-]; try reflexivity; try exact (B _ eq_refl)]); try discriminate.
    apply Forall_app. split; [exact A|]. repeat constructor.
  - destruct S; cbn [s_resp s_cur] in *. split; [|intros o [= <-]; reflexivity]. apply Forall_app. split; [exact A|]. repeat constructor.
Qed.
