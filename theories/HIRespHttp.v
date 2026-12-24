(** * SD228-SD229 (file HIRespHttp): the response direction on the HTTP/1.1 model

    SD-II-C (docs/sd-ii-c-v1.md).  The response writer and reader of
    [RPair]: a server writes responses [ws] ([rw_ok] each, a
    close-delimited one only last), a client reads with a faithful reader
    ([rfaithful]: every RFC response profile, [RPair.rfaithful_spec]).

    SD228, R1 for responses.  [resp_r1]: the client takes, in order, exactly
    the responses the server wrote, a prefix of them (it stops at a refusal
    and after a response that ends the connection).  This is the
    response-direction analogue of [TwoHop.fbe_stream_prefix], stated on
    views, not on byte offsets.

    SD229, R7 on the same execution.  [ans] lists, for each written
    response, the request it answers.  The client gives the j-th response
    it reads to its j-th outstanding request (RFC 9112 §9.2; every [rw_ok]
    response is final, status 200 to 999).
    - [resp_r1_r7]: R1 holds whatever [ans] is, and R7 holds exactly when
      the responses the client read answer requests 0, 1, ... in order.
    - [resp_in_order]: a server that answers in order gives R7.
    - [resp_swapped]: answers in the wrong order, R1 still holds, and R7
      fails as soon as the client reads a response (PH-42).
    - [joint_r7]: with the request direction ([RPairs.rpair_gen]: the back
      end reads a prefix of the forwarded requests and answers each), R7
      holds for the requests the front end forwarded.

    Connection state (SDII-F10): what the reader stops at bounds the
    obligation, so a close ends the waiting of the later requests; a 1xx,
    101 or a tunnel is outside [rw_ok] and outside this model. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response FwdSer ReqFwd RPair RPairs.
From FvHttp Require HIResp.
Import ListNotations.

Definition finals (l : list nat) : list HIResp.resp := map (fun a => HIResp.Resp (Some a) true) l.

Definition Below (n : nat) (l : list nat) : Prop := Forall (fun a => a < n) l.

Lemma emits_finals n : forall l s, HIResp.Emits n s (finals l) <-> l = seq s (length l) /\ Below n l.
Proof.
  induction l as [|a l IH]; intros s; cbn [finals map length seq].
  - split; [intros _; split; [reflexivity|constructor]|intros _; constructor].
  - split.
    + intros H. inversion H as [|k q L Hq|k q L Hq]; subst. apply IH in Hq as [E B].
      split; [rewrite <- E; reflexivity|constructor; assumption].
    + intros [E B]. injection E as -> E'. inversion B; subst. constructor; [assumption|]. apply IH. split; assumption.
Qed.

Lemma r7_finals n l : HIResp.R7 HIResp.r_final n (finals l) <-> l = seq 0 (length l) /\ Below n l.
Proof. rewrite HIResp.r7_iff_emits, emits_finals. tauto. Qed.

Lemma below_seq n k : k <= n -> Below n (seq 0 k).
Proof. intros L. apply Forall_forall. intros a Ia. apply in_seq in Ia. lia. Qed.

(** SD228, SD229 *)
Theorem resp_r1_r7 rd eof ws (ans : list nat) n :
  rfaithful rd -> rs_ok eof ws -> length ans = length ws ->
  exists k, k <= length ws /\
    rd_stream rd eof (map rw_m ws) (flat_map rw_bytes ws) = map rw_view (firstn k ws) /\
    (HIResp.R7 HIResp.r_final n (finals (firstn k ans)) <-> firstn k ans = seq 0 k /\ Below n (firstn k ans)).
Proof.
  intros Hrd Hok La. destruct (rd_stream_prefix rd eof ws [] Hrd Hok) as (k & Lk & E).
  rewrite app_nil_r in E. exists k. split; [exact Lk|]. split; [exact E|].
  rewrite r7_finals, length_firstn. replace (Nat.min k (length ans)) with k by lia. tauto.
Qed.

Lemma firstn_seq_s k : forall s m, k <= m -> firstn k (seq s m) = seq s k.
Proof. induction k as [|k IH]; intros s [|m] L; [reflexivity|reflexivity|lia|]. cbn. f_equal. apply IH. lia. Qed.

Lemma firstn_seq0 k m : k <= m -> firstn k (seq 0 m) = seq 0 k.
Proof. apply firstn_seq_s. Qed.

Theorem resp_in_order rd eof ws n : rfaithful rd -> rs_ok eof ws -> length ws <= n ->
  exists k, k <= length ws /\ rd_stream rd eof (map rw_m ws) (flat_map rw_bytes ws) = map rw_view (firstn k ws) /\
    HIResp.R7 HIResp.r_final n (finals (firstn k (seq 0 (length ws)))).
Proof.
  intros Hrd Hok Ln. destruct (resp_r1_r7 rd eof ws (seq 0 (length ws)) n Hrd Hok (length_seq _ _)) as (k & Lk & E & R).
  exists k. split; [exact Lk|]. split; [exact E|]. apply R. rewrite (firstn_seq0 k (length ws) Lk).
  split; [reflexivity|apply below_seq; lia].
Qed.

Theorem resp_swapped rd eof ws n : rfaithful rd -> rs_ok eof ws -> length ws = 2 ->
  exists k, k <= 2 /\ rd_stream rd eof (map rw_m ws) (flat_map rw_bytes ws) = map rw_view (firstn k ws) /\
    (1 <= k -> ~ HIResp.R7 HIResp.r_final n (finals (firstn k [1; 0]))).
Proof.
  intros Hrd Hok L2. destruct (resp_r1_r7 rd eof ws [1; 0] n Hrd Hok (eq_sym L2)) as (k & Lk & E & R).
  exists k. split; [lia|]. split; [exact E|]. intros K H. apply R in H as [S _].
  destruct k as [|k]; [lia|]. cbn in S. discriminate S.
Qed.

(** SD229 with the request direction: answers to the forwarded requests, in order. *)
(** ** SDII-F13: a prefix of views, not R1

    [resp_r1_r7] states [ResponseViewPrefix]: the client's views are the
    first views written.  R1 also needs the start, the footprint and the
    writer of each response; equal views do not give them
    ([view_not_bytes]: two writes, one view, different bytes).  The
    byte-level R1 of responses is SD234 (SD-II-D). *)
Definition ResponseViewPrefix (rd : rreader) (eof : bool) (ws : list rwrite) : Prop :=
  exists k, k <= length ws /\ rd_stream rd eof (map rw_m ws) (flat_map rw_bytes ws) = map rw_view (firstn k ws).

Theorem resp_view_prefix rd eof ws : rfaithful rd -> rs_ok eof ws -> ResponseViewPrefix rd eof ws.
Proof.
  intros Hrd Hok. destruct (rd_stream_prefix rd eof ws [] Hrd Hok) as (k & Lk & E).
  rewrite app_nil_r in E. exists k. auto.
Qed.

Definition w_ok (rs : bytes) : rwrite :=
  mkRw (fun _ => []) [x47; x45; x54] [x48; x54; x54; x50; x2f; x31; x2e; x31] 1 200 rs [] OLen [x61].

Theorem view_not_bytes : rw_view (w_ok [x4f; x4b]) = rw_view (w_ok [x41]) /\ rw_bytes (w_ok [x4f; x4b]) <> rw_bytes (w_ok [x41]).
Proof. split; [reflexivity|vm_compute; discriminate]. Qed.

(** SDII-F14: the attribution [seq 0 k] is the in-order construction of
    [RPairs.rpair_gen] (answer [i] is [serve] of request [i]), given, not
    derived from response events; so this is R7 under that construction,
    not R7 of a general HTTP/1.1 execution.  SD237 (SD-II-D)
    derives the attribution from events. *)
Theorem joint_r7 (P : rwrite -> Prop) rd eof ws vs serve :
  rfaithful rd -> (forall w, P w -> rw_ok w) -> (exists j, j <= length ws /\ vs = map qw_view (firstn j ws)) ->
  answers P eof serve ->
  exists k, k <= length ws /\
    rd_stream rd eof (map qw_m ws) (flat_map rw_bytes (upto_close (map serve vs))) =
      map (fun w => rw_view (serve (qw_view w))) (firstn k ws) /\
    HIResp.R7 HIResp.r_final (length ws) (finals (seq 0 k)).
Proof.
  intros Hrd HP Hv Ha. destruct (rpair_gen P rd eof ws vs serve Hrd HP Hv Ha) as (k & Lk & E).
  exists k. split; [exact Lk|]. split; [exact E|]. apply r7_finals. rewrite length_seq. split; [reflexivity|apply below_seq, Lk].
Qed.
