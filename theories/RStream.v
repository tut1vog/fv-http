(** * Response streams on one connection (RFC 9112 §9.2, §9.3, §6.3)

    A client with outstanding requests reads, for each of them in order,
    one exchange (interim responses, then a final one).  It stops when a
    response closes the connection, switches it to another protocol, is
    invalid, or is incomplete.  What remains after the last outstanding
    request has been answered is not read as a response.

    - RFC 9112 §9.2: "A client that has more than one outstanding request
      on a connection MUST maintain a list of outstanding requests in the
      order sent and MUST associate each received response message on that
      connection to the first outstanding request that has not yet
      received a final (non-1xx) response."
    - §9.2: "If a client receives data on a connection that doesn't have
      outstanding requests, the client MUST NOT consider that data to be a
      valid response."
    - §6.3: after "the final response to the last request on a connection
      has been completely received", remaining data is not processed "as
      a separate response".

    Main result [rstream_comparable]: two clients with any response
    profiles read prefix-comparable sequences of exchanges from the same
    bytes.  This is the response-direction counterpart of
    [Stream.stream_comparable]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Response.
Import ListNotations.

Inductive rstop :=
| RSExtra (rest : bytes)   (** every outstanding request answered; [rest] is not a response *)
| RSClose (rest : bytes)   (** a response closed the connection *)
| RSTunnel (rest : bytes)  (** the connection now carries another protocol *)
| RSReject                 (** an invalid or incomplete response *)
| RSWait.                  (** waiting for more input *)

(** RFC 9112 §9.2: data received between responses "MUST NOT" be taken
    as a response "unless the data consists only of one or more CRLF
    (which can be discarded per Section 2.2)". *)
Fixpoint drop_crlf (x : bytes) : bytes :=
  match x with
  | b1 :: ((b2 :: r) as t) => if byte_eqb b1 CR && byte_eqb b2 LF then drop_crlf r else x
  | _ => x
  end.

(** [ms] lists the outstanding requests, oldest first: each one's method
    and whether it offered Upgrade (a 101 to a request that did not is
    ignored, see [interim_up]). *)
Fixpoint rstream (rp : RProfile) (eof : bool) (ms : list (bytes * bool)) (x : bytes)
  : list (list response) * rstop :=
  match ms with
  | [] => ([], RSExtra x)
  | (m, up) :: ms' =>
      match spec_exchange rp eof up m (drop_crlf x) with
      | Ok (rs, c) rest =>
          match c with
          | CKeep => let (l, s) := rstream rp eof ms' rest in (rs :: l, s)
          | CClose => ([rs], RSClose rest)
          | CTunnel => ([rs], RSTunnel rest)
          end
      | Err _ => ([], RSReject)
      | More | OutOfFuel => if eof then ([], RSReject) else ([], RSWait)
      end
  end.

Definition xsim : list response -> list response -> Prop := Forall2 rsp_sim.

Lemma xsim_sym a b : xsim a b -> xsim b a.
Proof. induction 1; constructor; auto using rsp_sim_sym. Qed.

Definition xprefix (l1 l2 : list (list response)) : Prop :=
  exists l2a t, l2 = l2a ++ t /\ Forall2 xsim l1 l2a.
Definition xcomparable l1 l2 : Prop := xprefix l1 l2 \/ xprefix l2 l1.

Lemma xprefix_nil l : xprefix [] l.
Proof. exists [], l. split; [reflexivity|constructor]. Qed.

Lemma xprefix_one a b l : xsim a b -> xprefix [a] (b :: l).
Proof. intros H. exists [b], l. split; [reflexivity|constructor; [exact H|constructor]]. Qed.

Lemma xcomparable_cons a b l1 l2 : xsim a b -> xcomparable l1 l2 -> xcomparable (a :: l1) (b :: l2).
Proof.
  intros Hab [(l2a & t & -> & H)|(l1a & t & -> & H)].
  - left. exists (b :: l2a), t. split; [reflexivity|constructor; assumption].
  - right. exists (a :: l1a), t. split; [reflexivity|constructor; [apply xsim_sym; exact Hab|exact H]].
Qed.

(** Two profiles that both complete an exchange on the same bytes read the
    same responses and stop at the same byte. *)
Lemma spec_exchange_unique p q eof up m x rs1 c1 rest1 rs2 c2 rest2 :
  spec_exchange p eof up m x = Ok (rs1, c1) rest1 -> spec_exchange q eof up m x = Ok (rs2, c2) rest2 ->
  xsim rs1 rs2 /\ rest1 = rest2.
Proof.
  intros E1 E2. apply exchange_exec_sound in E1, E2. exact (exchange_unique _ _ _ _ _ _ _ _ _ _ _ _ E1 E2).
Qed.

Theorem rstream_comparable p q eof ms x :
  xcomparable (fst (rstream p eof ms x)) (fst (rstream q eof ms x)).
Proof.
  revert x. induction ms as [|[m up] ms IH]; intros x; simpl; [left; apply xprefix_nil|].
  destruct (spec_exchange p eof up m (drop_crlf x)) as [[rs1 c1] rest1| | |] eqn:Ep;
    destruct (spec_exchange q eof up m (drop_crlf x)) as [[rs2 c2] rest2| | |] eqn:Eq;
    try (destruct eof; simpl; first [left; apply xprefix_nil|right; apply xprefix_nil]);
    try (destruct c1; [destruct (rstream p eof ms rest1)|..]; simpl; right; apply xprefix_nil);
    try (destruct c2; [destruct (rstream q eof ms rest2)|..]; simpl; left; apply xprefix_nil);
    try (left; apply xprefix_nil); try (right; apply xprefix_nil).
  destruct (spec_exchange_unique _ _ _ _ _ _ _ _ _ _ _ _ Ep Eq) as [Hs <-].
  destruct c1, c2; simpl.
  - destruct (rstream p eof ms rest1) as [l1 s1] eqn:E1.
    destruct (rstream q eof ms rest1) as [l2 s2] eqn:E2. simpl.
    apply xcomparable_cons; [exact Hs|]. specialize (IH rest1). rewrite E1, E2 in IH. exact IH.
  - destruct (rstream p eof ms rest1). right. apply xprefix_one, xsim_sym, Hs.
  - destruct (rstream p eof ms rest1). right. apply xprefix_one, xsim_sym, Hs.
  - destruct (rstream q eof ms rest1). left. apply xprefix_one, Hs.
  - left. exists [rs2], []. split; [reflexivity|constructor; [exact Hs|constructor]].
  - left. exists [rs2], []. split; [reflexivity|constructor; [exact Hs|constructor]].
  - destruct (rstream q eof ms rest1). left. apply xprefix_one, Hs.
  - left. exists [rs2], []. split; [reflexivity|constructor; [exact Hs|constructor]].
  - left. exists [rs2], []. split; [reflexivity|constructor; [exact Hs|constructor]].
Qed.

(** At most one exchange per outstanding request: data with no request
    waiting for it is never read as a response. *)
Theorem rstream_bounded rp eof ms x : length (fst (rstream rp eof ms x)) <= length ms.
Proof.
  revert x. induction ms as [|[m up] ms IH]; intros x; simpl; [lia|].
  destruct (spec_exchange rp eof up m (drop_crlf x)) as [[rs c] rest| | |]; [|simpl; lia|destruct eof; simpl; lia|destruct eof; simpl; lia].
  destruct c; simpl; [|lia|lia].
  specialize (IH rest). destruct (rstream rp eof ms rest). simpl in *. lia.
Qed.
