(** * Y07: one security statement for HTTP/1.1, HTTP/2 and HTTP/3 front ends

    [XSecure ids Front R got]: the back end's commits [got] each have a
    front-end request, and no front-end request is used twice.

    - [ids]: for the i-th back-end commit, the front-end unit it comes
      from -- a position on hop 1 for HTTP/1.1, a stream id for HTTP/2
      and HTTP/3 (nginx's commit list);
    - [Front u q]: [q] is the request the front end's unit [u] carried,
      as nginx read it in this execution;
    - [R q a]: the declared relation between that request and the back
      end's request [a] ([ScopeCompose.R_chain] for the HTTP/1.1 chain,
      [H2Chain.R_h2] for HTTP/2 and HTTP/3: nginx's [NgxPolicy], then the
      back end's reading).

    XSecure (ids, Front, R, got) :=
      (forall i a, got[i] = a -> exists u q, ids[i] = u /\ Front u q /\ R q a) /\
      (forall i j < |got|, ids[i] = ids[j] -> i = j).

    [h1_xsecure], [h2_xsecure], [h3_xsecure]: every reachable state of the
    three joint executions ([ChainTrace.JReach], [H2Chain.HReach],
    [H3Chain.J3Reach]) satisfies it, the last two with the bytes nginx
    sends and the run's [rt_ok].  [xsecure_prefix]: it is closed under
    taking a prefix of the back end's commits, so it holds at every
    moment of a run, not only at the end. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair ReqFwdSp CompSpec CompStream CompTrace InstIdent InstH1
  NgxPolicy NgxH2Pair ScopeCompose ChainTrace H2Chain H3Chain.
From FvHttp Require H2State QpackH3 Qpack H3Msg H1Ser Abnf Hpack.
Import ListNotations.

Definition XSecure {Q} (ids : list nat) (Front : nat -> Q -> Prop) (R : Q -> request -> Prop) (got : list request) : Prop :=
  (forall i a, nth_error got i = Some a -> exists u q, nth_error ids i = Some u /\ Front u q /\ R q a) /\
  (forall i j, i < length got -> j < length got -> nth i ids 0 = nth j ids 0 -> i = j).

Lemma xsecure_prefix {Q} ids (Front : nat -> Q -> Prop) R got k :
  XSecure ids Front R got -> XSecure ids Front R (firstn k got).
Proof.
  intros [C Inj]. split.
  - intros i a E. apply nth_error_firstn_some in E. exact (C i a E).
  - intros i j Li Lj E. rewrite length_firstn in Li, Lj. apply Inj; [lia|lia|exact E].
Qed.

(** ** HTTP/1.1 -> nginx -> HTTP/1.1 *)
Section H1.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variable Rb : request -> request -> Prop.
  Hypothesis Hf2 : faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2.
  Hypothesis Hs2 : accept_stable mr2.

  (** The client's i-th request on hop 1. *)
  Definition front_h1 (S : jst) (u : nat) (q : request) : Prop := nth_error (map qw_full (s_fwd _ _ _ (j1 S))) u = Some q.

  Theorem h1_xsecure S : JReach lim early hostv buffering part mr2 S ->
    XSecure (seq 0 (length (s_got _ _ _ (j2 S)))) (front_h1 S) (fun q a => R_chain Rb hostv a q) (s_got _ _ _ (j2 S)).
  Proof.
    intros H. destruct (chain_trace_safe lim early hostv buffering part mr2 Rb Hf2 Hs2 S H) as (_ & P).
    split.
    - intros i a Ea. destruct (Forall2_nth_l _ _ _ (prefix_by_k _ _ _ P) i a Ea) as (q & Eq & Hr).
      apply nth_error_firstn_some in Eq.
      assert (Li : i < length (s_got _ _ _ (j2 S))) by (apply nth_error_Some; congruence).
      exists i, q. split; [rewrite nth_error_seq; destruct (Nat.ltb_spec i (length (s_got _ _ _ (j2 S)))); [reflexivity|lia]|].
      split; [exact Eq|exact Hr].
    - intros i j Li Lj E. rewrite !seq_nth in E by assumption. lia.
  Qed.
End H1.

(** ** HTTP/2 -> nginx -> HTTP/1.1 *)
Definition front_h2 (S : hj) (u : nat) (q : request) : Prop := exists x, In (u, x) (h_log S) /\ h2_req x = Some q.

Theorem h2_xsecure p r limit early hostv buffering part hp ch q S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
  HReach p r limit early hostv buffering part hp ch qw_bytes_sp (spec_full_mr q) S -> rt_ok (h_ws S) ->
  XSecure (h_cm S) (front_h2 S) (R_h2 hostv) (s_got _ _ _ (h_s2 S)).
Proof.
  intros Hh Hp H Rt. destruct (h2_chain_corresp_sp p r limit early hostv buffering part hp ch q S Hh Hp H Rt) as [C Inj].
  split; [|exact Inj].
  intros i a Ea. destruct (C i a Ea) as (s & w & x & rin & Es & _ & El & _ & _ & Er & Hr).
  exists s, rin. split; [exact Es|]. split; [|exact Hr]. exists x. split; [exact (nth_error_In _ _ El)|exact Er].
Qed.

(** ** HTTP/3 -> nginx -> HTTP/1.1 *)
Definition front_h3 (reject : nat -> bool) (S : j3) (u : nat) (q : request) : Prop :=
  exists c0 x, In (u, c0, x) (t_log (j_h3 S)) /\ H3Req reject c0 u x q.

Theorem h3_xsecure lim early reject mp qpf sget promised hostv buffering part q t0 S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
  J3Reach lim early reject mp qpf sget promised hostv buffering part qw_bytes_sp (spec_full_mr q) t0 S ->
  rt_ok (t_ws (j_h3 S)) ->
  XSecure (t_cm (j_h3 S)) (front_h3 reject S) (R_h2 hostv) (s_got _ _ _ (j_s2 S)).
Proof.
  intros Hh Hp H Rt. destruct (h3_chain_corresp_sp lim early reject mp qpf sget promised hostv buffering part q t0 S Hh Hp H Rt)
    as [C Inj].
  split; [|exact Inj].
  intros i a Ea. destruct (C i a Ea) as (s & w & c0 & x & rin & Es & _ & El & _ & _ & Hr & R).
  exists s, rin. split; [exact Es|]. split; [|exact R]. exists c0, x. split; [exact (nth_error_In _ _ El)|exact Hr].
Qed.
