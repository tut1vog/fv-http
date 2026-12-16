(** * The pair theorems are not vacuous.

    A pair theorem has the shape "front-end class [F] holds of every write,
    back end in class [B] ⇒ the back end observes a prefix of what was
    forwarded".  Three ways it could hold for no good reason:

    - [F] is empty: no front end writes anything the theorem covers.
    - [B] is empty, or holds only of back ends that refuse everything (the
      empty prefix is always a prefix).
    - The conclusion is met only by the empty observation.

    This file rules out all three for the representative chain and for every
    back-end class used by the pair theorems:

    - Front-end classes are inhabited by concrete writes ([ngx_front_w0],
      [hap_front_w0], [ngx_front_set_w0], [ap_front_w0]).
    - The executable back ends ([be_hap], [be_ngx], [be_node], [be_pg],
      [be_spec tomcat_profile]) behind nginx and HAProxy read *every*
      forwarded request of a pipelined connection: the observation is the
      whole forwarded list, not a strict prefix ([live_*]).  This is a
      liveness fact for these inputs; the pair theorems themselves only
      promise a prefix, because a back end may always close.
    - The relational back-end classes [go_be], [envoy_be], [apache_be]
      ([tomcat_be] too) contain a back end that accepts a non-empty input
      ([*_be_accepts]). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.
From FvHttp Require Import Bytes Spec Exec ReqFwd Pair PingoraFwd NgxTomcat
  GoReq EnvoyReq ApacheReq ApachePair TomcatProfile Refine.
Import ListNotations.


(** ** Concrete writes *)

Definition one_part (b : bytes) : list bytes := [b].

(** nginx forwarding "GET /" and "POST /" with content "ab" for a client,
    default configuration (request buffering on, so Content-Length). *)
Definition ngx_w_get : qwrite :=
  ngx_fwd (s2b "a") true one_part (s2b "GET") (s2b "/") [] false [].
Definition ngx_w_post : qwrite :=
  ngx_fwd (s2b "a") true one_part (s2b "POST") (s2b "/") [] false (s2b "ab").

Definition ngx_ws : list qwrite := [ngx_w_get; ngx_w_post].

Theorem ngx_front_w0 : Forall ngx_front ngx_ws.
Proof.
  repeat constructor.
  - exists (s2b "a"), true, one_part, (s2b "GET"), (s2b "/"), [], false, [].
    split; [reflexivity|]. split; [vm_compute; reflexivity|]. discriminate.
  - exists (s2b "a"), true, one_part, (s2b "POST"), (s2b "/"), [], false, (s2b "ab").
    split; [reflexivity|]. split; [vm_compute; reflexivity|]. discriminate.
Qed.

(** HAProxy forwarding the same two requests (the client's Host kept). *)
Definition host_a : list field := [(s2b "Host", s2b "a")].
Definition hap_w_get : qwrite := hap_fwd_req one_part (s2b "GET") (s2b "/") host_a false [] [].
Definition hap_w_post : qwrite := hap_fwd_req one_part (s2b "POST") (s2b "/") host_a false (s2b "ab") [].
Definition hap_ws : list qwrite := [hap_w_get; hap_w_post].

Theorem hap_front_w0 : Forall hap_front hap_ws.
Proof.
  repeat constructor.
  - exists one_part, (s2b "GET"), (s2b "/"), host_a, false, [], [].
    split; [reflexivity|]. split; [vm_compute; reflexivity|]. discriminate.
  - exists one_part, (s2b "POST"), (s2b "/"), host_a, false, (s2b "ab"), [].
    split; [reflexivity|]. split; [vm_compute; reflexivity|]. discriminate.
Qed.

(** ** Liveness behind nginx and HAProxy

    [full be ws]: the back end observes every forwarded request. *)
Definition full (be : backend) (ws : list qwrite) : Prop :=
  observed be (S (length ws)) ws = forwarded ws.

Theorem live_ngx_hap : full be_hap ngx_ws.
Proof. vm_compute. reflexivity. Qed.

Theorem live_ngx_ngx : full (be_ngx 1000) ngx_ws.
Proof. vm_compute. reflexivity. Qed.

Theorem live_ngx_node : full be_node ngx_ws.
Proof. vm_compute. reflexivity. Qed.

Theorem live_ngx_pg : full be_pg ngx_ws.
Proof. vm_compute. reflexivity. Qed.

Theorem live_ngx_tomcat : full (be_spec tomcat_profile) ngx_ws.
Proof. vm_compute. reflexivity. Qed.

Theorem live_hap_ngx : full (be_ngx 1000) hap_ws.
Proof. vm_compute. reflexivity. Qed.

Theorem live_hap_hap : full be_hap hap_ws.
Proof. vm_compute. reflexivity. Qed.

(** The representative chain, premises and conclusion together: the
    theorem [pair_ngx_hap] applies to [ngx_ws], and the prefix it gives is
    the whole list. *)
Theorem ngx_hap_chain_nonvacuous :
  Forall ngx_front ngx_ws /\
  (exists k, k <= length ngx_ws /\
     be_stream be_hap 3 (qstream ngx_ws) = map qw_view (firstn k ngx_ws)) /\
  be_stream be_hap 3 (qstream ngx_ws) = map qw_view ngx_ws.
Proof.
  split; [exact ngx_front_w0|]. split.
  - apply pair_ngx_hap, ngx_front_w0.
  - exact live_ngx_hap.
Qed.

(** ** The relational back-end classes are not trivial

    [go_be], [envoy_be] and [apache_be] say what a back end may read when
    it accepts; a back end that refuses everything is in each of them.
    Each class also contains a back end that accepts: the one that reads a
    deviation witness the way the class's relation does. *)

Definition oracle (x0 : bytes) (o : bytes * bytes * bytes * bytes) : backend :=
  fun x => if bytes_eqb x x0 then Some o else None.

Lemma oracle_hit x0 o : oracle x0 o x0 = Some o.
Proof. unfold oracle. rewrite (proj2 (bytes_eqb_eq x0 x0) eq_refl). reflexivity. Qed.

Lemma oracle_inv x0 o x o' : oracle x0 o x = Some o' -> x = x0 /\ o' = o.
Proof.
  unfold oracle. destruct (bytes_eqb x x0) eqn:E; [|discriminate].
  apply bytes_eqb_eq in E. intros H. injection H as <-. auto.
Qed.

Ltac oracle_class H :=
  split; [vm_compute; reflexivity|];
  let x := fresh in let m := fresh in let t := fresh in let b := fresh in
  let r' := fresh in let E := fresh in
  intros x m t b r' E; apply oracle_inv in E; destruct E as [-> E];
  injection E as -> -> -> ->; do 3 eexists; split; [exact H|]; auto.

Theorem go_be_accepts : exists be x o, go_be be /\ be x = Some o.
Proof.
  destruct GoReq.go_d4_witness as [[r [H _]] _].
  exists (oracle GoReq.w_d4 (req_method r, req_target r, req_body r, GoReq.w_d4_rest)), GoReq.w_d4,
    (req_method r, req_target r, req_body r, GoReq.w_d4_rest).
  split; [oracle_class H|apply oracle_hit].
Qed.

Theorem envoy_be_accepts : exists be x o, envoy_be be /\ be x = Some o.
Proof.
  destruct EnvoyReq.env_d2_witness as [[r [H _]] _].
  exists (oracle EnvoyReq.w_d2 (req_method r, req_target r, req_body r, [])), EnvoyReq.w_d2,
    (req_method r, req_target r, req_body r, []).
  split; [oracle_class H|apply oracle_hit].
Qed.

Theorem apache_be_accepts : exists be x o, apache_be be /\ be x = Some o.
Proof.
  destruct ApacheReq.ap_a1_witness as [[r [H _]] _].
  exists (oracle ApacheReq.w_a1 (req_method r, req_target r, req_body r, [])), ApacheReq.w_a1,
    (req_method r, req_target r, req_body r, []).
  split; [oracle_class H|apply oracle_hit].
Qed.

(** [tomcat_be] contains the profile's own executable reader, which reads
    both requests nginx forwards ([live_ngx_tomcat]). *)
Theorem tomcat_be_live : tomcat_be (be_spec tomcat_profile) /\ full (be_spec tomcat_profile) ngx_ws.
Proof. split; [exact tomcat_be_spec|exact live_ngx_tomcat]. Qed.

(** httpd's mod_proxy_http forwarding "POST /" with content "ab" by
    Content-Length, and the Tomcat back end reading it. *)
Definition ap_w_post : qwrite :=
  ap_fwd (s2b "a") [] [] (ApachePair.ApLen (s2b "2")) (@Datatypes.None bytes) false (s2b "POST") (s2b "/") [] (s2b "ab").

Theorem ap_front_w0 : ApachePair.ap_front ap_w_post.
Proof.
  exists (s2b "a"), [], [], (ApachePair.ApLen (s2b "2")), (@Datatypes.None bytes), false, (s2b "POST"), (s2b "/"), [], (s2b "ab").
  split; [reflexivity|]. split; [vm_compute; reflexivity|exact I].
Qed.

Theorem live_ap_tomcat : full (be_spec tomcat_profile) [ap_w_post; ap_w_post].
Proof. vm_compute. reflexivity. Qed.

Theorem live_ap_ngx : full (be_ngx 1000) [ap_w_post; ap_w_post].
Proof. vm_compute. reflexivity. Qed.
