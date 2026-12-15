(** * Pairs, both directions: requests forwarded, answers matched

    Each theorem here takes a request-direction pair theorem (the back end
    reads a prefix of the forwarded requests: [Pair], [PingoraFwd],
    [NgxNode], [NgxTomcat]) and adds the response direction ([RPair],
    [RPairImpl], [RespWriters]): whatever the back-end application answers,
    as long as the back end's writer produced it, the front end's response
    parser reads, for the i-th request it forwarded, the back end's answer
    to that request, and nothing else.  No input can make a front end hand
    one client's request the answer to another (response queue poisoning)
    in these pairs.

    The statement, [reads_answers rd eof ws vs serve]: on a connection
    where the front end forwarded [ws] and the back end read [vs], if the
    back end writes [serve v] for each [v] it read (stopping after a
    close-delimited answer, [upto_close]), the front end's reader [rd]
    takes, for the forwarded requests in order, a prefix of
    [rw_view (serve (qw_view w))].

    [answers P eof serve]: every answer is a write of the back end's writer
    [P] and answers the method it was given; a close-delimited answer only
    on a connection that then closes. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response FwdSer ReqFwd RPair RPairImpl RespWriters.
From FvHttp Require Pair PingoraFwd ReqFwdDev NgxNode NgxTomcat.
Import ListNotations.

Definition reads_answers (rd : rreader) (eof : bool) (ws : list qwrite) (vs : list (bytes * bytes * bytes))
    (serve : bytes * bytes * bytes -> rwrite) : Prop :=
  exists k, k <= length ws /\
    rd_stream rd eof (map qw_m ws) (flat_map rw_bytes (upto_close (map serve vs))) =
    map (fun w => rw_view (serve (qw_view w))) (firstn k ws).

Definition answers (P : rwrite -> Prop) (eof : bool) (serve : bytes * bytes * bytes -> rwrite) : Prop :=
  forall v, P (serve v) /\ rw_m (serve v) = fst (fst v) /\ (rw_fr (serve v) = OClose -> eof = true).

Lemma rpair_gen (P : rwrite -> Prop) rd eof ws vs serve :
  rfaithful rd -> (forall w, P w -> rw_ok w) ->
  (exists j, j <= length ws /\ vs = map qw_view (firstn j ws)) ->
  answers P eof serve -> reads_answers rd eof ws vs serve.
Proof.
  intros Hrd HP [j [_ Hj]] Hs. apply exchange_pair_of; [exact Hrd|exists j; exact Hj|].
  intros v. destruct (Hs v) as (H1 & H2 & H3). auto.
Qed.

(** Any RFC response profile in front, any faithful back end whose writes
    are [rw_ok]. *)
Theorem rpair_rfc_reader rp be fuel eof ws serve :
  faithful be -> Forall qw_ok ws -> answers rw_ok eof serve ->
  reads_answers (rd_spec rp) eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hbe Hws Hs. apply (rpair_gen rw_ok); [apply rfaithful_spec|auto| |exact Hs].
  exact (be_stream_prefix be fuel ws Hbe Hws).
Qed.

(** ** nginx and HAProxy *)

(** nginx in front, HAProxy behind. *)
Theorem rpair_ngx_hap lim fuel eof ws serve :
  Forall Pair.ngx_front ws -> answers HapW.hap_writes eof serve ->
  reads_answers (rd_ngx lim) eof ws (be_stream be_hap fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen HapW.hap_writes); [apply rfaithful_ngx|exact HapW.hap_writes_ok| |exact Hs].
  exact (Pair.pair_ngx_hap fuel ws Hws).
Qed.

(** HAProxy in front, nginx behind.  HAProxy forwards HTTP/1.1. *)
Theorem rpair_hap_ngx lim fuel eof ws serve :
  Forall Pair.hap_front ws -> answers NgxW.ngx_writes eof serve ->
  reads_answers (rd_hap true) eof ws (be_stream (be_ngx lim) fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen NgxW.ngx_writes); [apply rfaithful_hap|exact NgxW.ngx_writes_ok| |exact Hs].
  exact (Pair.pair_hap_ngx lim fuel ws Hws).
Qed.

Theorem rpair_ngx_ngx lim lim' fuel eof ws serve :
  Forall Pair.ngx_front ws -> answers NgxW.ngx_writes eof serve ->
  reads_answers (rd_ngx lim') eof ws (be_stream (be_ngx lim) fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen NgxW.ngx_writes); [apply rfaithful_ngx|exact NgxW.ngx_writes_ok| |exact Hs].
  exact (Pair.pair_ngx_ngx lim fuel ws Hws).
Qed.

Theorem rpair_hap_hap fuel eof ws serve :
  Forall Pair.hap_front ws -> answers HapW.hap_writes eof serve ->
  reads_answers (rd_hap true) eof ws (be_stream be_hap fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen HapW.hap_writes); [apply rfaithful_hap|exact HapW.hap_writes_ok| |exact Hs].
  exact (Pair.pair_hap_hap fuel ws Hws).
Qed.

(** ** Pingora in front *)

Theorem rpair_pg_ngx upg lim fuel eof ws serve :
  Forall PingoraFwd.pg_front ws -> answers NgxW.ngx_writes eof serve ->
  reads_answers (rd_pg upg) eof ws (be_stream (be_ngx lim) fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen NgxW.ngx_writes); [apply rfaithful_pg|exact NgxW.ngx_writes_ok| |exact Hs].
  exact (PingoraFwd.pair_pg_ngx lim fuel ws Hws).
Qed.

Theorem rpair_pg_hap upg fuel eof ws serve :
  Forall PingoraFwd.pg_front ws -> answers HapW.hap_writes eof serve ->
  reads_answers (rd_pg upg) eof ws (be_stream be_hap fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen HapW.hap_writes); [apply rfaithful_pg|exact HapW.hap_writes_ok| |exact Hs].
  exact (PingoraFwd.pair_pg_hap fuel ws Hws).
Qed.

(** ** Node.js in front of nginx *)

(** The application reads with llhttp and writes the upstream request
    with [http.request]; it reads the answer with llhttp's response
    parser. *)
Theorem rpair_node_ngx lim fuel eof ws serve :
  Forall ReqFwdDev.qw_ok_ctl ws -> answers NgxW.ngx_writes eof serve ->
  reads_answers rd_node eof ws (be_stream (be_ngx lim) fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen NgxW.ngx_writes); [apply rfaithful_node|exact NgxW.ngx_writes_ok| |exact Hs].
  exact (NgxNode.pair_node_ngx lim fuel ws Hws).
Qed.

(** ** Node.js behind *)

(** For Node.js the writer predicate [node_writes] carries the proviso
    on the application ([node_honest]); [RespWriters.node_cl_poison]
    shows it cannot be dropped.  Node.js never delimits an answer to an
    HTTP/1.1 request by closing, so [eof] is free. *)
Theorem rpair_ngx_node lim fuel eof ws serve :
  Forall Pair.ngx_front ws -> answers node_writes eof serve ->
  reads_answers (rd_ngx lim) eof ws (be_stream PingoraFwd.be_node fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen node_writes); [apply rfaithful_ngx|exact node_writes_rw| |exact Hs].
  exact (PingoraFwd.pair_ngx_node fuel ws Hws).
Qed.

Theorem rpair_hap_node fuel eof ws serve :
  Forall Pair.hap_front ws -> answers node_writes eof serve ->
  reads_answers (rd_hap true) eof ws (be_stream PingoraFwd.be_node fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen node_writes); [apply rfaithful_hap|exact node_writes_rw| |exact Hs].
  exact (PingoraFwd.pair_hap_node fuel ws Hws).
Qed.

Theorem rpair_pg_node upg fuel eof ws serve :
  Forall PingoraFwd.pg_front ws -> answers node_writes eof serve ->
  reads_answers (rd_pg upg) eof ws (be_stream PingoraFwd.be_node fuel (qstream ws)) serve.
Proof.
  intros Hws Hs. apply (rpair_gen node_writes); [apply rfaithful_pg|exact node_writes_rw| |exact Hs].
  exact (PingoraFwd.pair_pg_node fuel ws Hws).
Qed.

(** ** Tomcat behind nginx *)

(** [be] is any back end in Tomcat's class ([NgxTomcat.tomcat_be]); the
    writer predicate [tc_writes] asks the application to write at least
    the length it announced. *)
Theorem rpair_ngx_tomcat be lim fuel eof ws serve :
  NgxTomcat.tomcat_be be -> Forall NgxTomcat.ngx_front_set ws -> answers tc_writes eof serve ->
  reads_answers (rd_ngx lim) eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hb Hws Hs. apply (rpair_gen tc_writes); [apply rfaithful_ngx|exact tc_writes_rw| |exact Hs].
  exact (NgxTomcat.pair_ngx_tomcat be fuel ws Hb Hws).
Qed.
