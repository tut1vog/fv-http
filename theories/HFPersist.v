(** * HF-III-C, does the connection persist (HF111, HF112; RFC 9112 §9.3, §9.6, Appendix C.2.2)

    "A recipient determines whether a connection is persistent or not based
    on the protocol version and Connection header field in the most recently
    received message": four cases, in order.  [Persists px rsp minor fs b]:
    a recipient, a proxy or not ([px]), of a response or a request ([rsp]),
    may determine [b].  It is a relation in one case only: whether to honor
    the HTTP/1.0 "keep-alive" mechanism is the recipient's wish.

    [Spec.persistent] is this for a recipient that is no proxy and wishes
    to honor it ([persists_origin]); for a proxy a condition on the
    requests of HTTP/1.0 clients is added ([persists_iff],
    [proxy_10_closes]).

    That a connection persists is a permission, not a duty: "a client,
    server, or proxy MAY close the transport connection at any time"
    (§9.5). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response HFContext HFOctets HFServerRead HFClientRead.
Import ListNotations.

Definition keeps_alive (fs : list field) : bool := existsb (bytes_eqb s_keep_alive) (conn_options fs).

Inductive Persists (px rsp : bool) (minor : nat) (fs : list field) : bool -> Prop :=
| P_close : says_close fs = true -> Persists px rsp minor fs false
| P_11 : says_close fs = false -> 1 <= minor -> Persists px rsp minor fs true
| P_10 : says_close fs = false -> minor = 0 -> keeps_alive fs = true -> px = false \/ rsp = true -> Persists px rsp minor fs true
    (* "otherwise": no "keep-alive", a proxy with an HTTP/1.0 client, or no wish to honor it *)
| P_other : says_close fs = false -> minor = 0 -> Persists px rsp minor fs false.

Theorem persists_iff px rsp minor fs : Persists px rsp minor fs true <-> persistent minor fs = true /\ (1 <= minor \/ px = false \/ rsp = true).
Proof.
  unfold persistent. fold (says_close fs) (keeps_alive fs). split.
  - intros H. inversion H as [|C L|C Z K W|]; subst; rewrite C; cbn [negb andb].
    + split; [apply orb_true_iff; left; apply Nat.leb_le; exact L|auto].
    + rewrite K. split; [apply orb_true_r|auto].
  - intros [P W]. apply andb_true_iff in P as [C P]. apply negb_true_iff in C. destruct minor as [|k].
    + cbn [Nat.leb orb] in P. apply P_10; auto. destruct W as [W|W]; [lia|exact W].
    + apply P_11; [exact C|lia].
Qed.

(** From HTTP/1.1 on, and with "close", nothing is left to the recipient. *)
Theorem persists_exact px rsp minor fs b b' : 1 <= minor \/ says_close fs = true -> Persists px rsp minor fs b -> Persists px rsp minor fs b' -> b = b'.
Proof. intros D H H'. inversion H; inversion H'; subst; try reflexivity; destruct D; congruence || lia. Qed.

Theorem persists_origin rsp minor fs : Persists false rsp minor fs (persistent minor fs).
Proof.
  destruct (persistent minor fs) eqn:P; [apply persists_iff; auto|]. unfold persistent in P. fold (says_close fs) in P.
  destruct (says_close fs) eqn:C; [apply P_close; exact C|]. cbn [negb andb] in P. apply orb_false_iff in P as [P _]. apply Nat.leb_gt in P. apply P_other; [exact C|lia].
Qed.

Theorem persists_some px rsp minor fs : exists b, Persists px rsp minor fs b.
Proof.
  destruct (says_close fs) eqn:C; [exists false; apply P_close; exact C|]. destruct minor; [exists false; apply P_other; auto|exists true; apply P_11; [exact C|lia]].
Qed.

(** "A proxy server MUST NOT maintain a persistent connection with an
    HTTP/1.0 client", whatever that client asks for. *)
Theorem proxy_10_closes fs b : Persists true false 0 fs b -> b = false.
Proof. intros H. inversion H as [|? L|? ? ? [W|W]|]; subst; try reflexivity; [lia|discriminate W..]. Qed.
(** Towards a server the same proxy may honor it. *)
Theorem proxy_10_response fs : says_close fs = false -> keeps_alive fs = true -> Persists true true 0 fs true.
Proof. intros C K. apply P_10; auto. Qed.

Lemma persists_close px rsp minor fs : Persists px rsp minor fs true -> says_close fs = false.
Proof. intros H. inversion H; assumption. Qed.

(** ** The messages themselves *)

(** After the request [q], and after the response [r]. *)
Definition ReqPersists (px : bool) (q : request) : Prop := Persists px false (snd (req_version q)) (req_fields q) true.
Definition RspPersists (px : bool) (r : response) : Prop := Persists px true (snd (rsp_version r)) (rsp_fields r) true.

(** The recipient of HF-III-A leaves the connection open only where it
    persists; the proxy has one more reason to close. *)
Theorem kept_req x q r : Req lenient_req x q r false -> ReqPersists false q.
Proof.
  intros R. remember false as c eqn:Ec. destruct R as [? m t maj minor fs x1 b tr ? forced ? _ _ _ _ _ _ K]. destruct (K Ec) as [_ P].
  unfold ReqPersists. cbn [req_version req_fields snd]. apply persists_iff. auto.
Qed.
Theorem kept_req_proxy x q r : Req lenient_req x q r false -> (ReqPersists true q <-> 1 <= snd (req_version q)).
Proof.
  intros R. apply kept_req in R. unfold ReqPersists in *. rewrite persists_iff in *. destruct R as [P _]. split; [intros [_ [H|[H|H]]]; [exact H|discriminate H..]|auto].
Qed.
Theorem kept_rsp px m r : MayKeep m r -> RspPersists px r.
Proof. intros (_ & P & _). apply persists_iff. auto. Qed.

(** ** Ends that do not support persistence (§9.3)

    They say so in every message: a client in each request, a server in
    each response that has no 1xx status. *)
Definition SaysAlways (persist : bool) (fs : list field) : Prop := persist = false -> says_close fs = true.
