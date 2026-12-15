(** * Response writers of origin servers: Node.js and Tomcat

    [RPairImpl] has the writers of the two proxies (nginx, HAProxy).  The
    other back ends of the modelled pairs are application servers: Node.js
    behind nginx, Pingora or HAProxy ([PingoraFwd.pair_*_node]), Tomcat
    behind nginx ([NgxTomcat.pair_ngx_tomcat]).  What they write depends
    on what the application asks for, so each model takes the
    application's choices as input.

    Node.js 26.15.0, [ServerResponse] answering an HTTP/1.1 request
    (lib/_http_server.js, lib/internal/http/outgoing.js, [_storeHeader],
    [write_], [end]):
    - no content after HEAD, 204, 304 ([_hasBody = false]; writes are
      dropped);
    - if the application set neither Content-Length nor Transfer-Encoding:
      Content-Length when the whole body went to [end()] before the header
      was sent ([_contentLength] known), otherwise "Transfer-Encoding:
      chunked", each non-empty write one chunk with a lowercase hex size;
    - if the application set Content-Length, Node writes it and the body
      as given: [strictContentLength] is off by default, so nothing checks
      that they agree;
    - if the application set Transfer-Encoding, Node chunk-encodes the body
      when a value matches /(?:^|\W)chunked(?:$|\W)/i ([re_chunked]),
      except for 204 and 304; otherwise it writes the body raw.
    The model: [node_write].  [node_writes_ok]: when the application's
    framing fields are absent, or are one valid Content-Length equal to the
    length of what it writes, or are exactly one "Transfer-Encoding:
    chunked", the answer is an [rw_ok] write.  [node_cl_poison]: without
    that proviso a Content-Length the application gets wrong makes every
    RFC client, and nginx, read the rest of the body as the answer to the
    next request.

    Tomcat 11.0.30, [Http11Processor.prepareResponse] and the output
    filters (java/org/apache/coyote/http11/):
    - no content for 204, 205, 304 (VOID filter; 205 gets
      "Content-Length: 0") and for HEAD;
    - a known content length ([setContentLength], or "Content-Length" set
      as a header, which [org.apache.coyote.Response.checkSpecialHeader] turns into the same
      thing) is written as Content-Length, and the IDENTITY filter drops
      whatever the application writes past it;
    - otherwise chunked on HTTP/1.1, unless the application set
      "Connection: close", in which case the body is delimited by closing.
    The model: [tc_write].  [tc_writes_ok]: the answer is [rw_ok] when the
    application writes at least as many bytes as the length it announced
    (a shorter body is not modelled: see [docs/pair-response.md]).
    [tc_cl_truncates]: the same application mistake as [node_cl_poison]
    does nothing on Tomcat. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Response H1Ser RSer FwdSer ReqFwd RPair RPairImpl.
From FvHttp Require NgxFwd NgxResp.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition s2b (s : String.string) : bytes := NgxResp.s2b s.

Definition cl_f (n : nat) : field := NgxFwd.cl_field (N.of_nat n).
Definition te_f : field := NgxFwd.te_field.

Lemma cl_f_ok n : field_ok (cl_f n) = true. Proof. apply NgxFwd.cl_field_ok. Qed.
Lemma te_f_ok : field_ok te_f = true. Proof. apply NgxFwd.te_field_ok. Qed.
Lemma fv_cl_f_cl n : field_values s_content_length [cl_f n] = [dec n].
Proof. unfold cl_f, NgxFwd.cl_field. rewrite Nat2N.id. reflexivity. Qed.
Lemma fv_cl_f_te n : field_values s_transfer_encoding [cl_f n] = [].
Proof. reflexivity. Qed.
Lemma fv_te_f_te : field_values s_transfer_encoding [te_f] = [s_chunked]. Proof. reflexivity. Qed.
Lemma fv_te_f_cl : field_values s_content_length [te_f] = []. Proof. reflexivity. Qed.

(** ** Node.js *)

(** [\w] of a JavaScript regular expression. *)
Definition is_word (b : byte) : bool :=
  let n := Byte.to_nat b in
  ((48 <=? n) && (n <=? 57)) || ((65 <=? n) && (n <=? 90)) || ((97 <=? n) && (n <=? 122)) || (n =? 95).

Fixpoint re_chunked_go (prev_ok : bool) (u : bytes) : bool :=
  match u with
  | [] => false
  | b :: u' =>
      (prev_ok && bytes_eqb (lower (firstn 7 u)) s_chunked &&
       match skipn 7 u with [] => true | c :: _ => negb (is_word c) end)
      || re_chunked_go (negb (is_word b)) u'
  end.

(** [RE_TE_CHUNKED = /(?:^|\W)chunked(?:$|\W)/i]. *)
Definition re_chunked (v : bytes) : bool := re_chunked_go true v.

Example re_chunked_examples :
  re_chunked (s2b "chunked") = true /\ re_chunked (s2b "gzip, Chunked") = true /\
  re_chunked (s2b "chunked, gzip") = true /\ re_chunked (s2b "xchunked") = false /\
  re_chunked (s2b "chunked_x") = false.
Proof. vm_compute. repeat split. Qed.

Record node_res := mkNodeRes {
  nr_code : nat;
  nr_rs : bytes;
  nr_hs : list field;      (** the application's headers, in order *)
  nr_extra : list field;   (** what Node adds besides framing: Date, Connection, Keep-Alive *)
  nr_parts : list bytes;   (** the body, write by write *)
  nr_known : bool;         (** the whole body went to [end()] before the header: its length is known *)
}.

Definition node_has_body (m : bytes) (code : nat) : bool :=
  negb (bytes_eqb m s_HEAD) && negb ((code =? 204) || (code =? 304) || ((100 <=? code) && (code <? 200))).

Definition node_frame (m : bytes) (r : node_res) : list field * ofr :=
  let hb := node_has_body m (nr_code r) in
  let app_cl := negb (is_nil_list (field_values s_content_length (nr_hs r))) in
  let app_te := negb (is_nil_list (field_values s_transfer_encoding (nr_hs r))) in
  let ch := existsb re_chunked (field_values s_transfer_encoding (nr_hs r)) &&
            negb ((nr_code r =? 204) || (nr_code r =? 304)) in
  if negb hb then ([], OBodiless)
  else if app_cl || app_te then ([], if ch then OChunk (nr_parts r) [] else OLen)
  else if nr_known r then ([cl_f (length (concat (nr_parts r)))], OLen)
  else ([te_f], OChunk (nr_parts r) []).

Definition node_rw (m : bytes) (r : node_res) : rwrite :=
  mkRw hex m s_HTTP11 1 (nr_code r) (nr_rs r) (nr_hs r ++ nr_extra r ++ fst (node_frame m r))
    (snd (node_frame m r)) (concat (nr_parts r)).

(** The bytes Node writes. *)
Definition node_write (m : bytes) (r : node_res) : bytes := rw_bytes (node_rw m r).

(** The application's framing fields are honest: none, one valid
    Content-Length equal to the length of what it writes, or exactly one
    "Transfer-Encoding: chunked". *)
Definition node_honest (r : node_res) : Prop :=
  let cls := field_values s_content_length (nr_hs r) in
  let tes := field_values s_transfer_encoding (nr_hs r) in
  (cls = [] /\ tes = []) \/
  (tes = [] /\ exists w, cls = [w] /\ matches content_length w /\ decimal_value w = length (concat (nr_parts r))) \/
  (cls = [] /\ tes = [s_chunked]).

Definition node_ok (m : bytes) (r : node_res) : Prop :=
  200 <= nr_code r < 1000 /\ bytes_eqb m s_CONNECT = false /\
  matchb reason_phrase (nr_rs r) = true /\ bytes_eqb (trim_lws (SP :: nr_rs r)) (nr_rs r) = true /\
  forallb field_ok (nr_hs r ++ nr_extra r) = true /\
  field_values s_content_length (nr_extra r) = [] /\ field_values s_transfer_encoding (nr_extra r) = [] /\
  node_honest r.

Lemma no_body_node m code : 200 <= code -> no_body m code = negb (node_has_body m code).
Proof.
  intros H. unfold no_body, node_has_body.
  replace (code <? 200) with false by (symmetry; apply Nat.ltb_ge; exact H). rewrite !andb_false_r, !orb_false_r.
  destruct (bytes_eqb m s_HEAD), (code =? 204), (code =? 304); reflexivity.
Qed.

Lemma re_chunked_chunked : re_chunked s_chunked = true. Proof. vm_compute. reflexivity. Qed.

Theorem node_writes_ok m r : node_ok m r -> rw_ok (node_rw m r).
Proof.
  intros ([Hlo Hhi] & Hcn & Hr & Htr & Hfs & Hxcl & Hxte & Hh).
  assert (Htn : tunnel m (nr_code r) = false).
  { unfold tunnel. rewrite Hcn. replace (nr_code r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  assert (Hnb := no_body_node m (nr_code r) Hlo).
  unfold rw_ok, node_rw. cbn [rw_hx rw_m rw_v rw_minor rw_code rw_rs rw_fs rw_fr rw_body].
  assert (Hfr : forallb field_ok (fst (node_frame m r)) = true).
  { unfold node_frame. destruct (negb _); [reflexivity|]. destruct (_ || _); [reflexivity|].
    destruct (nr_known r); cbn [fst forallb]; rewrite ?cl_f_ok, ?te_f_ok; reflexivity. }
  split; [exact hex_hx_ok|]. split; [left; auto|]. split; [lia|]. split; [exact Hcn|].
  split; [exact Hr|]. split; [exact Htr|].
  split; [rewrite app_assoc, forallb_app, Hfs, Hfr; reflexivity|].
  unfold ofr_ok. rewrite !field_values_app, Hxcl, Hxte. cbn [app].
  unfold node_frame. rewrite Hnb in *.
  destruct (node_has_body m (nr_code r)) eqn:Ehb; cbn [negb fst snd].
  2:{ rewrite !app_nil_r. split.
      - destruct Hh as [[_ ->]|[[-> _]|[_ ->]]]; [left|left|right]; reflexivity.
      - split; [exact Htn|reflexivity]. }
  (* there is a body: 204 and 304 are excluded *)
  assert (Hn24 : (nr_code r =? 204) || (nr_code r =? 304) = false).
  { unfold node_has_body in Ehb. destruct ((nr_code r =? 204) || (nr_code r =? 304)); [|reflexivity].
    rewrite andb_false_r in Ehb. discriminate. }
  rewrite Hn24. cbn [negb]. rewrite andb_true_r.
  destruct Hh as [[Hc Ht]|[[Ht (w & Hc & Hw & Hwv)]|[Hc Ht]]]; rewrite Hc, Ht; cbn [is_nil_list negb orb existsb].
  - destruct (nr_known r); cbn [fst snd]; rewrite !app_nil_l.
    + rewrite fv_cl_f_cl, fv_cl_f_te. split; [left; reflexivity|].
      split; [exact Htn|]. split; [reflexivity|]. split; [reflexivity|].
      exists (dec (length (concat (nr_parts r)))). split; [reflexivity|]. apply dec_ok.
    + rewrite fv_te_f_te, fv_te_f_cl. split; [right; reflexivity|].
      split; [exact Htn|]. repeat split; reflexivity.
  - cbn [fst snd]. rewrite !app_nil_r. split; [left; reflexivity|].
    split; [exact Htn|]. split; [reflexivity|]. split; [reflexivity|]. exists w. auto.
  - rewrite re_chunked_chunked. cbn [orb fst snd]. rewrite !app_nil_r. split; [right; reflexivity|].
    split; [exact Htn|]. repeat split; reflexivity.
Qed.

Lemma node_rw_m m r : rw_m (node_rw m r) = m. Proof. reflexivity. Qed.
Lemma node_rw_not_close m r : rw_fr (node_rw m r) <> OClose.
Proof.
  unfold node_rw, node_frame. cbn [rw_fr].
  destruct (negb _); [discriminate|]. destruct (_ || _); [destruct (_ && _); discriminate|].
  destruct (nr_known r); discriminate.
Qed.

(** Node writes these for whatever the application asks, honest or not;
    [node_writes] is the honest part. *)
Definition node_writes (w : rwrite) : Prop := exists m r, node_ok m r /\ w = node_rw m r.

Lemma node_writes_rw w : node_writes w -> rw_ok w.
Proof. intros (m & r & H & ->). exact (node_writes_ok m r H). Qed.

(** ** Tomcat *)

Record tc_res := mkTcRes {
  tc_code : nat;
  tc_rs : bytes;
  tc_hs : list field;      (** the application's headers other than Content-Length and Transfer-Encoding,
                               and what Tomcat adds (Date, Connection, Content-Type) *)
  tc_len : option nat;     (** the content length the application announced *)
  tc_close : bool;         (** "Connection: close" among the headers *)
  tc_parts : list bytes;   (** the body, write by write *)
}.

Definition tc_void (m : bytes) (code : nat) : bool :=
  (code =? 204) || (code =? 205) || (code =? 304) || bytes_eqb m s_HEAD.

(** [prepareResponse]: 204 and 304 drop the length, 205 sets it to 0. *)
Definition tc_clen (r : tc_res) : option nat :=
  if (tc_code r =? 204) || (tc_code r =? 304) then None
  else if tc_code r =? 205 then Some 0 else tc_len r.

(** The fields Tomcat writes for framing, the framing, and the content
    that goes out after the filters. *)
Definition tc_frame (m : bytes) (r : tc_res) : list field * ofr * bytes :=
  let body := concat (tc_parts r) in
  match tc_clen r with
  | Some n =>
      if bytes_eqb m s_HEAD then ([cl_f n], OBodiless, [])
      else if tc_code r =? 205 then ([cl_f n], OLen, [])
      else ([cl_f n], OLen, firstn n body)
  | None =>
      if tc_void m (tc_code r) then ([], OBodiless, [])
      else if tc_close r then ([], OClose, body)
      else ([te_f], OChunk (tc_parts r) [], body)
  end.

Definition tc_rw (m : bytes) (r : tc_res) : rwrite :=
  mkRw hex m s_HTTP11 1 (tc_code r) (tc_rs r) (tc_hs r ++ fst (fst (tc_frame m r)))
    (snd (fst (tc_frame m r))) (snd (tc_frame m r)).

Definition tc_write (m : bytes) (r : tc_res) : bytes := rw_bytes (tc_rw m r).

Definition tc_ok (m : bytes) (r : tc_res) : Prop :=
  200 <= tc_code r < 1000 /\ bytes_eqb m s_CONNECT = false /\
  matchb reason_phrase (tc_rs r) = true /\ bytes_eqb (trim_lws (SP :: tc_rs r)) (tc_rs r) = true /\
  forallb field_ok (tc_hs r) = true /\
  field_values s_content_length (tc_hs r) = [] /\ field_values s_transfer_encoding (tc_hs r) = [] /\
  (forall n, tc_len r = Some n -> n <= length (concat (tc_parts r))).

Theorem tc_writes_ok m r : tc_ok m r -> rw_ok (tc_rw m r).
Proof.
  intros ([Hlo Hhi] & Hcn & Hr & Htr & Hfs & Hcl & Hte & Hlen).
  assert (Htn : tunnel m (tc_code r) = false).
  { unfold tunnel. rewrite Hcn. replace (tc_code r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  assert (Hnb : no_body m (tc_code r) = (tc_code r =? 204) || (tc_code r =? 304) || bytes_eqb m s_HEAD).
  { unfold no_body. replace (tc_code r <? 200) with false by (symmetry; apply Nat.ltb_ge; exact Hlo).
    rewrite !andb_false_r, !orb_false_r. destruct (bytes_eqb m s_HEAD), (tc_code r =? 204), (tc_code r =? 304); reflexivity. }
  assert (Hff : forallb field_ok (fst (fst (tc_frame m r))) = true).
  { unfold tc_frame. destruct (tc_clen r).
    - destruct (bytes_eqb m s_HEAD); [|destruct (tc_code r =? 205)]; cbn [fst forallb]; rewrite cl_f_ok; reflexivity.
    - destruct (tc_void m (tc_code r)); [reflexivity|]. destruct (tc_close r); [reflexivity|].
      cbn [fst forallb]. rewrite te_f_ok. reflexivity. }
  unfold rw_ok, tc_rw. cbn [rw_hx rw_m rw_v rw_minor rw_code rw_rs rw_fs rw_fr rw_body].
  split; [exact hex_hx_ok|]. split; [left; auto|]. split; [lia|]. split; [exact Hcn|].
  split; [exact Hr|]. split; [exact Htr|]. split; [rewrite forallb_app, Hfs, Hff; reflexivity|].
  unfold ofr_ok. rewrite !field_values_app, Hcl, Hte. cbn [app].
  unfold tc_frame, tc_clen, tc_void in *.
  destruct ((tc_code r =? 204) || (tc_code r =? 304)) eqn:E24.
  - (* 204, 304 *)
    assert (Hv : (tc_code r =? 204) || (tc_code r =? 205) || (tc_code r =? 304) || bytes_eqb m s_HEAD = true).
    { destruct (tc_code r =? 204); [reflexivity|]. cbn [orb] in E24 |- *. rewrite E24, orb_true_r. reflexivity. }
    rewrite Hv. cbn [fst snd app]. split; [left; reflexivity|]. split; [exact Htn|]. rewrite Hnb. reflexivity.
  - assert (Hnb' : no_body m (tc_code r) = bytes_eqb m s_HEAD) by (rewrite Hnb; reflexivity).
    rewrite Hnb'.
    destruct (tc_code r =? 205) eqn:E205.
    + (* 205: Content-Length: 0 *)
      destruct (bytes_eqb m s_HEAD) eqn:Eh; cbn [fst snd]; rewrite ?fv_cl_f_te, ?fv_cl_f_cl.
      * split; [left; reflexivity|]. split; [exact Htn|reflexivity].
      * split; [left; reflexivity|]. split; [exact Htn|]. split; [reflexivity|]. split; [reflexivity|].
        exists (dec 0). split; [reflexivity|]. apply dec_ok.
    + destruct (tc_len r) as [n|] eqn:El.
      * destruct (bytes_eqb m s_HEAD) eqn:Eh; cbn [fst snd]; rewrite ?fv_cl_f_te, ?fv_cl_f_cl.
        -- split; [left; reflexivity|]. split; [exact Htn|reflexivity].
        -- split; [left; reflexivity|]. split; [exact Htn|]. split; [reflexivity|]. split; [reflexivity|].
           exists (dec n). split; [reflexivity|]. split; [apply dec_ok|]. rewrite (proj2 (dec_ok n)). symmetry.
           apply firstn_length_le. exact (Hlen n eq_refl).
      * destruct (bytes_eqb m s_HEAD) eqn:Eh.
        -- rewrite !orb_true_r. cbn [fst snd]. split; [left; reflexivity|]. split; [exact Htn|reflexivity].
        -- rewrite !orb_false_r, E24. destruct (tc_close r); cbn [fst snd].
           ++ split; [left; reflexivity|]. split; [exact Htn|]. repeat split.
           ++ rewrite fv_te_f_te, fv_te_f_cl. split; [right; reflexivity|]. split; [exact Htn|].
              repeat split.
Qed.


Lemma tc_rw_m m r : rw_m (tc_rw m r) = m. Proof. reflexivity. Qed.

(** Close-delimited only when the application asked for "Connection:
    close" and gave no length. *)
Lemma tc_rw_close m r : rw_fr (tc_rw m r) = OClose -> tc_close r = true.
Proof.
  unfold tc_rw, tc_frame. cbn [rw_fr]. destruct (tc_clen r).
  - destruct (bytes_eqb m s_HEAD); [discriminate|]. destruct (tc_code r =? 205); discriminate.
  - destruct (tc_void m (tc_code r)); [discriminate|]. destruct (tc_close r); [reflexivity|discriminate].
Qed.

Definition tc_writes (w : rwrite) : Prop := exists m r, tc_ok m r /\ w = tc_rw m r.

Lemma tc_writes_rw w : tc_writes w -> rw_ok w.
Proof. intros (m & r & H & ->). exact (tc_writes_ok m r H). Qed.

(** ** The proviso on Node.js is needed: an application's wrong
    Content-Length poisons the response queue *)

Definition crlf : bytes := [CR; LF].
Definition get : bytes := s2b "GET".
Definition n_extra : list field := [(s2b "Date", s2b "Tue, 15 Dec 2026 08:00:00 GMT"); (s2b "Connection", s2b "keep-alive")].

(** What the application writes as the body of its first answer: bytes
    that read as a whole response. *)
Definition injected : bytes := s2b "HTTP/1.1 200 OK" ++ crlf ++ s2b "Content-Length: 4" ++ crlf ++ crlf ++ s2b "evil".

(** First answer: the application sets "Content-Length: 0" (say, computed
    before it decided to write a body) and writes [injected]; Node.js
    sends both.  Second answer: an honest one. *)
Definition n_bad : node_res := mkNodeRes 200 (s2b "OK") [(s2b "Content-Length", s2b "0")] n_extra [injected] false.
Definition n_good : node_res := mkNodeRes 200 (s2b "OK") [] n_extra [s2b "real"] true.

Definition n_wire : bytes := node_write get n_bad ++ node_write get n_good.

Lemma n_good_ok : node_ok get n_good.
Proof.
  unfold node_ok, n_good. cbn [nr_code nr_rs nr_hs nr_extra nr_parts].
  split; [lia|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. left. split; reflexivity.
Qed.

Lemma n_bad_not_honest : ~ node_honest n_bad.
Proof.
  unfold node_honest. cbn. intros [[H _]|[[_ (w & Hw & _ & Hv)]|[H _]]]; try discriminate.
  injection Hw as <-. vm_compute in Hv. discriminate.
Qed.

(** The answers the application meant, in order. *)
Example n_meant : [rw_view (node_rw get n_bad); rw_view (node_rw get n_good)] =
  [(200, injected); (200, s2b "real")].
Proof. vm_compute. reflexivity. Qed.

(** What every front end reads for its two requests: the second client
    gets [injected], the application's real second answer is left on the
    connection. *)
Lemma ncp_rfc : rd_stream (rd_spec rstrict) false [get; get] n_wire = [(200, []); (200, s2b "evil")].
Proof. vm_compute. reflexivity. Qed.

Theorem node_cl_poison :
  rd_stream (rd_spec rstrict) false [get; get] n_wire = [(200, []); (200, s2b "evil")] /\
  rd_stream (rd_ngx 4096) false [get; get] n_wire = [(200, []); (200, s2b "evil")] /\
  rd_stream (rd_hap true) false [get; get] n_wire = [(200, []); (200, s2b "evil")] /\
  rd_stream rd_node false [get; get] n_wire = [(200, []); (200, s2b "evil")].
Proof. split; [exact ncp_rfc|]. vm_compute. repeat split. Qed.

(** Pingora is not fooled: it reuses an upstream connection only when
    nothing is left in the buffer after a response ([resp_reuse]), so it
    takes the first answer and drops the connection. *)
Theorem node_cl_pg_stops : rd_stream (rd_pg false) false [get; get] n_wire = [(200, [])].
Proof. vm_compute. reflexivity. Qed.

(** The same application mistake on Tomcat: [setContentLength(0)] and the
    same body.  The IDENTITY filter drops what goes past the length, so
    every front end reads the two answers Tomcat meant to send. *)
Definition t_bad : tc_res := mkTcRes 200 (s2b "OK") n_extra (Some 0) false [injected].
Definition t_good : tc_res := mkTcRes 200 (s2b "OK") n_extra (Some 4) false [s2b "real"].
Definition t_wire : bytes := tc_write get t_bad ++ tc_write get t_good.

Theorem tc_cl_truncates :
  rd_stream (rd_spec rstrict) false [get; get] t_wire = [(200, []); (200, s2b "real")] /\
  rd_stream (rd_ngx 4096) false [get; get] t_wire = [(200, []); (200, s2b "real")] /\
  [rw_view (tc_rw get t_bad); rw_view (tc_rw get t_good)] = [(200, []); (200, s2b "real")].
Proof. vm_compute. repeat split. Qed.
