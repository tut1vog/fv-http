(** * Apache httpd 2.4.72: the response direction

    The request direction is [ApachePair]: httpd in front of, and behind,
    the modelled servers, each reading a prefix of what the other wrote.
    Here the answers.

    httpd as a back end (modules/http/http_filters.c
    [ap_http_header_filter], server/protocol.c [ap_content_length_filter],
    modules/http/http_protocol.c [ap_set_keepalive]):
    - 204 and 304: no content; Content-Length and Transfer-Encoding are
      removed ([ap_http_header_filter]); HEAD: no content;
    - a known length (set by the handler, or computed by the
      CONTENT_LENGTH filter when the whole body and EOS come in the first
      brigade) goes out as Content-Length;
    - otherwise, on a persistent HTTP/1.1 connection, "Transfer-Encoding:
      chunked" (the CHUNK filter, one chunk per brigade);
    - otherwise (keep-alive off, an HTTP/1.0 client, or the connection
      closing anyway) the content is delimited by closing.
    This is Tomcat's [tc_rw] with "keep-alive" in place of "Connection:
    close" and without 205; the model is [ap_rw], defined through it.
    httpd does not cut a body that runs past a Content-Length a handler
    set: [ap_ok] asks the handler's length to be the length it writes
    (the same proviso as [RespWriters.node_honest]; as a reverse proxy
    httpd writes the length of the body it read, so the proviso holds).
    [ap_writes_tc]: every write in the model is a Tomcat write
    ([RespWriters.tc_writes]), hence [rw_ok].

    httpd as a front end (modules/proxy/proxy_util.c
    [ap_proxy_read_headers], mod_proxy_http.c [ap_proxy_http_process_response]):
    httpd reads the backend's status line and headers leniently (bare LF
    line ends, a backend's stray "HTTP/x.x nnn" lines inside the header
    are skipped, the first of two Content-Length values wins) and then the
    body with the same HTTP_IN filter it uses for requests.  None of this
    is an executable model here; [ap_rd] is the class of readers that,
    whenever they take a response, take one that RFC 9112's most lenient
    response profile also reads there ([Response.Resp rlenient]), and
    never read a response from no bytes.  On the bytes of a well-formed
    answer, which is all a modelled back end writes, the leniencies above
    never apply, so httpd is in the class there; [rd_spec rlenient] is a
    member ([ap_rd_lenient]).  [rfaithful_ap]: every member is a faithful
    reader ([RPair.rfaithful]), by [Response.resp_unique].

    The pairs, both directions ([RPairs.reads_answers]): httpd in front of
    nginx, HAProxy, Tomcat and httpd ([rpair_ap_ngx], [rpair_ap_hap],
    [rpair_ap_tomcat], [rpair_ap_ap]); httpd behind nginx, HAProxy and
    Pingora ([rpair_ngx_ap], [rpair_hap_ap], [rpair_pg_ap]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Response H1Ser RSer FwdSer ReqFwd RPair RPairImpl RespWriters RPairs ReqFwdDev ApacheReq ApachePair.
From FvHttp Require NgxTomcat PingoraFwd XReqLine.
Import ListNotations.

(** ** httpd's writer *)

Record ap_res := mkApRes {
  ar_code : nat;
  ar_rs : bytes;
  ar_hs : list field;      (** the handler's headers other than Content-Length and
                               Transfer-Encoding, and what httpd adds (Date, Server,
                               Connection, Keep-Alive) *)
  ar_len : option nat;     (** the length known before the header goes out *)
  ar_keep : bool;          (** [ap_set_keepalive] keeps the connection (HTTP/1.1) *)
  ar_parts : list bytes;   (** the body, brigade by brigade *)
}.

Definition ap_to_tc (r : ap_res) : tc_res :=
  mkTcRes (ar_code r) (ar_rs r) (ar_hs r) (ar_len r) (negb (ar_keep r)) (ar_parts r).

Definition ap_rw (m : bytes) (r : ap_res) : rwrite := tc_rw m (ap_to_tc r).

Definition ap_ok (m : bytes) (r : ap_res) : Prop :=
  tc_ok m (ap_to_tc r) /\ ar_code r <> 205 /\
  (forall n, ar_len r = Some n -> n = length (concat (ar_parts r))).

Definition ap_writes (w : rwrite) : Prop := exists m r, ap_ok m r /\ w = ap_rw m r.

Lemma ap_writes_tc w : ap_writes w -> tc_writes w.
Proof. intros (m & r & [H _] & ->). exists m, (ap_to_tc r). split; [exact H|reflexivity]. Qed.

Lemma ap_writes_rw w : ap_writes w -> rw_ok w.
Proof. intros H. exact (tc_writes_rw w (ap_writes_tc w H)). Qed.

(** Close-delimited only when httpd does not keep the connection. *)
Lemma ap_rw_close m r : rw_fr (ap_rw m r) = OClose -> ar_keep r = false.
Proof. intros H. apply tc_rw_close in H. cbn [ap_to_tc tc_close] in H. destruct (ar_keep r); [discriminate|reflexivity]. Qed.

(** With the proviso the whole body goes out: nothing is cut. *)
Lemma ap_rw_whole m r : ap_ok m r -> rw_fr (ap_rw m r) = OLen ->
  rw_body (ap_rw m r) = concat (ar_parts r).
Proof.
  intros (_ & H205 & Hlen) Hf. unfold ap_rw, tc_rw, tc_frame, tc_clen in *. cbn [rw_fr rw_body ap_to_tc tc_code tc_len tc_close tc_parts] in *.
  destruct ((ar_code r =? 204) || (ar_code r =? 304)).
  - destruct (tc_void m (ar_code r)); [discriminate|]. destruct (negb (ar_keep r)); discriminate.
  - replace (ar_code r =? 205) with false in * by (symmetry; apply Nat.eqb_neq; exact H205).
    destruct (ar_len r) as [n|] eqn:El.
    + destruct (bytes_eqb m s_HEAD); [discriminate|]. cbn [snd].
      rewrite (Hlen n eq_refl). apply firstn_all.
    + destruct (tc_void m (ar_code r)); [discriminate|]. destruct (negb (ar_keep r)); discriminate.
Qed.

(** ** httpd's reader *)

Definition ap_rd (rd : rreader) : Prop :=
  (forall eof m, rd eof m [] = None) /\
  forall eof m x c b r k, rd eof m x = Some (c, b, r, k) ->
    exists rsp c', Resp rlenient eof m x rsp r c' /\ c = rsp_status rsp /\ b = rsp_body rsp.

Theorem rfaithful_ap rd : ap_rd rd -> rfaithful rd.
Proof.
  intros [H0 H]. split; [exact H0|].
  intros w eof y Hw Hc.
  destruct (rd eof (rw_m w) (rw_bytes w ++ y)) as [[[[c b] r] k]|] eqn:E; [|exact I].
  destruct (H _ _ _ _ _ _ _ E) as (rsp & c' & HR & -> & ->).
  destruct (rw_strict w eof y Hw Hc) as [c0 Hs].
  destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ HR Hs) as [(_ & Est & _ & _ & Eb & _) ->].
  cbn [rsp_status rsp_body] in Est, Eb. unfold rw_view. rewrite Est, Eb. auto.
Qed.

(** The class is not empty: RFC 9112's most lenient response reader. *)
Lemma ap_rd_lenient : ap_rd (rd_spec rlenient).
Proof.
  split; [exact (proj1 (rfaithful_spec rlenient))|].
  intros eof m x c b r k E. unfold rd_spec in E.
  pose proof (spec_resp_sound RoleUA rlenient eof m x (rprofile_le_floor_lenient RoleUA)) as Hs.
  destruct (spec_resp rlenient eof m x) as [rsp rest cn| |]; [|discriminate|discriminate].
  cbn in Hs. exists rsp, cn.
  destruct cn; try discriminate E; injection E as <- <- <- _; auto.
Qed.

(** ** httpd in front *)

Theorem rpair_ap_ngx rd lim fuel eof ws serve :
  ap_rd rd -> Forall ap_front ws -> answers NgxW.ngx_writes eof serve ->
  reads_answers rd eof ws (be_stream (be_ngx lim) fuel (qstream ws)) serve.
Proof.
  intros Hrd Hws Hs. apply (rpair_gen NgxW.ngx_writes); [apply rfaithful_ap; exact Hrd|exact NgxW.ngx_writes_ok| |exact Hs].
  exact (pair_ap_ngx lim fuel ws Hws).
Qed.

Theorem rpair_ap_hap rd fuel eof ws serve :
  ap_rd rd -> Forall ap_front ws -> answers HapW.hap_writes eof serve ->
  reads_answers rd eof ws (be_stream be_hap fuel (qstream ws)) serve.
Proof.
  intros Hrd Hws Hs. apply (rpair_gen HapW.hap_writes); [apply rfaithful_ap; exact Hrd|exact HapW.hap_writes_ok| |exact Hs].
  exact (pair_ap_hap fuel ws Hws).
Qed.

Theorem rpair_ap_tomcat rd be fuel eof ws serve :
  ap_rd rd -> NgxTomcat.tomcat_be be -> Forall ap_front ws -> answers tc_writes eof serve ->
  reads_answers rd eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hrd Hb Hws Hs. apply (rpair_gen tc_writes); [apply rfaithful_ap; exact Hrd|exact tc_writes_rw| |exact Hs].
  exact (pair_ap_tomcat be fuel ws Hb Hws).
Qed.

Theorem rpair_ap_ap rd be fuel eof ws serve :
  ap_rd rd -> apache_be be -> Forall ap_front ws -> answers ap_writes eof serve ->
  reads_answers rd eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hrd Hb Hws Hs. apply (rpair_gen ap_writes); [apply rfaithful_ap; exact Hrd|exact ap_writes_rw| |exact Hs].
  exact (pair_ap_ap be fuel ws Hb Hws).
Qed.

(** ** httpd behind *)

Theorem rpair_ngx_ap be lim fuel eof ws serve :
  apache_be be -> Forall NgxTomcat.ngx_front_vis ws -> answers ap_writes eof serve ->
  reads_answers (rd_ngx lim) eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hb Hws Hs. apply (rpair_gen ap_writes); [apply rfaithful_ngx|exact ap_writes_rw| |exact Hs].
  exact (pair_ngx_ap be fuel ws Hb Hws).
Qed.

Theorem rpair_hap_ap be fuel eof ws serve :
  apache_be be -> Forall (fun w => hap_front_dev w /\ forallb XReqLine.vis_byte (qw_t w) = true) ws ->
  answers ap_writes eof serve ->
  reads_answers (rd_hap true) eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hb Hws Hs. apply (rpair_gen ap_writes); [apply rfaithful_hap|exact ap_writes_rw| |exact Hs].
  exact (pair_hap_ap be fuel ws Hb Hws).
Qed.

Theorem rpair_pg_ap upg be fuel eof ws serve :
  apache_be be -> Forall PingoraFwd.pg_front ws -> answers ap_writes eof serve ->
  reads_answers (rd_pg upg) eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hb Hws Hs. apply (rpair_gen ap_writes); [apply rfaithful_pg|exact ap_writes_rw| |exact Hs].
  exact (pair_pg_ap be fuel ws Hb Hws).
Qed.
