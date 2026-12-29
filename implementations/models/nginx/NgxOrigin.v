(** * DELTA04: nginx 1.31.10 as an origin

    [NgxSide] with a handler that makes a response of its own, whole at
    once, by the method of the request that the object holds: a file, a
    "return", an error page.  The response is any that nginx's header filter
    writes with a length ([resp_ok]); no field that is outside of the filter
    is left out, whatever a proxy in front would do with it.

    The state, the initial state, the steps, the port and the facts are all
    here or in [NgxSide]; nothing of the client is ([nginx_origin]).

    Outside: 204 and 304, chunked responses, responses that end with the
    connection.  The header filter writes the length as an [off_t]; the
    model puts no bound on it.  No axiom. *)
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
(** ngx_http_header_filter: the places are those of Content-Length and Connection. *)
Definition resp_fields (r : resp) : list field :=
  r_pre r ++ [(n_length, dec (length (r_body r)))] ++ r_mid r ++ [(n_connection, if r_keep r then v_keep else v_close)] ++ r_post r.
Definition resp_body (m : bytes) (r : resp) : bytes := if bytes_eqb m s_HEAD then [] else r_body r.
Definition resp_text (m : bytes) (r : resp) : bytes := msg_text (r_code r) (r_why r) (resp_fields r) (resp_body m r).
(** A field that the filter does not write itself. *)
Definition other_field (f : field) : bool :=
  field_ok f && negb (bytes_eqb (lower (fst f)) s_content_length) && negb (bytes_eqb (lower (fst f)) s_transfer_encoding) && negb (bytes_eqb (lower (fst f)) s_connection).
Record resp_ok (r : resp) : Prop := mkRespOk {
  ro_code : 200 <= r_code r < 600; ro_some : r_code r <> 204 /\ r_code r <> 304; ro_why : reason_good (r_why r) = true;
  ro_pre : forallb other_field (r_pre r) = true; ro_mid : forallb other_field (r_mid r) = true; ro_post : forallb other_field (r_post r) = true }.

(** ** The role *)
Definition holds (s : st) (f : obj -> Prop) : Prop := exists o, s_cur s = Some o /\ f o.
Inductive origin_step (cd : code) (s s' : st) : Prop :=
| OSide : side cd s s' -> origin_step cd s s'
| OAnswer h b m r : answer h b false s s' -> resp_ok r -> h ++ b = resp_text m r ->
    holds s (fun o => Meth (o_c o) m /\ r_keep r = o_keep o /\ (o_left o = false -> whole (o_c o))) -> origin_step cd s s'.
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
