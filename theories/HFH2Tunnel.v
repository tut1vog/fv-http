(** RFC 9113 §8.5. Classic CONNECT, one established stream. The payload
    equality applies to completed directional transfers; transport
    buffering and failures use the prefix and error rules below. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec HFH2Fields HFH2Frames HFH2Message.
Import ListNotations.
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require Import HFUri.

Definition established (tcp_open : bytes -> Prop) q st r host :=
  valid base (Request s_CONNECT) q /\
  field_values (B ":authority") q = [host] /\ port_ok host = true /\ tcp_open host /\
  valid base (Response st) r /\ 200 <= st < 300.

Theorem tunnel_target tcp q st r host :
  established tcp q st r host ->
  field_values (B ":scheme") q = [] /\ field_values (B ":path") q = [] /\
  Abnf.matches connect_authority host /\ host_of host <> [].
Proof.
  intros [Q [A _]]. destruct (classic_connect _ Q) as (S & P & v & E & H).
  rewrite A in E. injection E as <-. auto.
Qed.

(** RFC 9110 §9.3.6. Parsing a syntactically valid authority is
    insufficient for a successful connection, even if [tcp_open] is
    supplied by a permissive transport model. *)
Theorem established_port tcp q st r host :
  established tcp q st r host -> 1 <= target_port host <= 65535.
Proof.
  intros [_ [_ [P _]]]. unfold port_ok in P.
  rewrite andb_true_iff, !Nat.leb_le in P. exact P.
Qed.

Theorem reject_bad_port tcp q st r host :
  port_ok host = false -> ~ established tcp q st r host.
Proof. intros E [_ [_ [P _]]]. congruence. Qed.

Inductive packet :=
| TunnelData (fin : bool) (data : bytes)
| Reset | WindowUpdate | Priority | OtherFrame.

Inductive verdict := Allowed | StreamError.
Definition connected p :=
  match p with OtherFrame => StreamError | _ => Allowed end.

Theorem connected_restriction f :
  connected f = Allowed <->
  (exists fin d, f = TunnelData fin d) \/ f = Reset \/ f = WindowUpdate \/ f = Priority.
Proof.
  destruct f; split; intros H; try reflexivity; try discriminate; eauto.
  destruct H as [(? & ? & E)|[E|[E|E]]]; discriminate.
Qed.

Theorem invalid_stream : connected OtherFrame = StreamError.
Proof. reflexivity. Qed.

Inductive error_source := TcpReset | TcpFailure | StreamFailure | ConnectionFailure.
Inductive propagation := SendConnectError | SendTcpReset.
Definition propagate e :=
  match e with
  | TcpReset | TcpFailure => SendConnectError
  | StreamFailure | ConnectionFailure => SendTcpReset
  end.

Theorem reset_tcp : propagate StreamFailure = SendTcpReset /\
                    propagate ConnectionFailure = SendTcpReset.
Proof. split; reflexivity. Qed.

Theorem reset_stream : propagate TcpReset = SendConnectError /\
                       propagate TcpFailure = SendConnectError.
Proof. split; reflexivity. Qed.

(** After projecting out stream management, a DATA frame and a TCP
    segment each contribute a sequence of bytes and one closure bit.
    The segmentation can differ on each side. *)
Definition part := (bool * bytes)%type.
Definition text (xs : list part) := flat_map snd xs.
Definition closed (xs : list part) := exists init d,
  xs = init ++ [(true,d)] /\ Forall (fun p => fst p = false) init.
Definition prefix (input output : list part) :=
  exists waiting, text input = text output ++ waiting.
Definition complete (input output : list part) :=
  closed input /\ closed output /\ text input = text output.

Definition duplex (client tcp_out tcp_in server : list part) :=
  complete client tcp_out /\ complete tcp_in server.

Theorem complete_prefix i o : complete i o -> prefix i o.
Proof. intros [_ [_ E]]. exists []. rewrite app_nil_r. exact E. Qed.

Theorem fin_only_last xs pre d post :
  closed xs -> xs = pre ++ (true,d)::post -> post = [].
Proof.
  intros (init & t & E & F) H. rewrite E in H. clear E.
  revert init F H. induction pre as [|p ps IH]; intros [|i init] F H; cbn in H.
  - congruence.
  - injection H as -> _. inversion F; subst. discriminate.
  - destruct ps; discriminate.
  - injection H as _ H. inversion F; subst. eapply IH; eassumption.
Qed.

Theorem fin_both_ways a b c d :
  duplex a b c d -> closed a /\ closed b /\ closed c /\ closed d /\
    text a = text b /\ text c = text d.
Proof. unfold duplex, complete. tauto. Qed.

Example empty_fin : complete [(true,[])] [(true,[])].
Proof.
  assert (C : closed [(true,[])]) by (exists [],[]; split; constructor).
  exact (conj C (conj C eq_refl)).
Qed.

Example resegment x y :
  complete [(false,x);(true,y)] [(true,x ++ y)].
Proof.
  split; [exists [(false,x)],y; split; [reflexivity|repeat constructor]|].
  split; [exists [],(x ++ y); split; constructor|].
  unfold text. cbn. repeat rewrite app_nil_r. reflexivity.
Qed.
