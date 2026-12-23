(** * TD-L2-II-B: the four witnesses in one statement

    The four mechanism explanations of TD-L2 (L2-1 .. L2-4) state their
    witnesses with three execution functions: [ReqFwd.be_stream],
    [Stream.stream] and [NgxNgx.ngx_rd] (via [NgxNgx.rd1]).  All three
    are already instances of one abstraction, the message reader
    [CompStream.mreader] and its stream [CompStream.mstream]:

    - [ReqFwd.be_stream_mstream]: [be_stream be = mstream (be_mr be)];
    - [CompInst.spec_view_mstream]: the views of [Stream.stream_fuel q]
      are [mstream (spec_view_mr q)];
    - [NgxNgx.ngx_rd_rloop]: [ngx_rd] is [CompSched.rloop] over
      [ngx_mr]; on the one read of [rd1] it agrees with
      [mstream (ngx_mr ..)] on the instance below ([l24_common]).

    This file restates each witness on [mstream], as [Excess mr fuel x n]:
    the reader takes more than a reference count [n] of requests, and,
    where the report has one, the control on the same bytes or the same
    message takes exactly [n].  Nothing new is assumed; every statement
    is a fixed instance.  [n] is a reference count: only where the bytes
    are [ReqFwd.qstream ws] does [excess_refutes] tie it to the writes,
    as [length ws] (L2-1, L2-4).  No axioms. *)

From Stdlib Require Import List Arith.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec.
From FvHttp Require Exec CompStream CompInst Refine ReqFwd BodyDev Pair Kettle NgxReq NgxNgx H2Msg H2Trans H2Stream TSL2 TSL2X.
Import ListNotations.
Import String.StringSyntax.
Open Scope string_scope.

(** The common statement: the reader takes more than [n] requests. *)
Definition Excess {Q A} (mr : CompStream.mreader Q A) (fuel : nat) (x : list A) (n : nat) : Prop :=
  n < length (CompStream.mstream mr fuel x).

(** Exactly [n]: the control. *)
Definition Exact {Q A} (mr : CompStream.mreader Q A) (fuel : nat) (x : list A) (n : nat) : Prop :=
  length (CompStream.mstream mr fuel x) = n.

(** ** L2-1 (CL.0): one forwarded write, two requests *)

Definition r_l21 (d : BodyDev.BodyDev) := ReqFwd.be_mr (BodyDev.be_xspec d strict).
Definition x_l21 : bytes := ReqFwd.qstream [TSL2.kw].

Theorem l21_common : CompStream.mstream (r_l21 BodyDev.cl0_all) 3 x_l21 = TSL2.two.
Proof. unfold r_l21, x_l21. rewrite <- ReqFwd.be_stream_mstream, TSL2.cl0_iff_skip. reflexivity. Qed.

Theorem l21_excess : Excess (r_l21 BodyDev.cl0_all) 3 x_l21 1 /\ Exact (r_l21 BodyDev.rfc_bdev) 3 x_l21 1.
Proof.
  unfold Excess, Exact, r_l21, x_l21. rewrite <- !ReqFwd.be_stream_mstream, !TSL2.cl0_iff_skip.
  split; cbn; auto.
Qed.

(** ** L2-2 (HTTP/2 downgrade): one message, two requests; capped, one *)

Definition x_l22 (cap : bool) : bytes :=
  match H2Stream.front_progressive H2Msg.p_loose cap H2Trans.t_base H2Stream.fl_cl0 [H2Trans.evil_request] [] with
  | Some (x, _) => x
  | None => []
  end.
Definition r_l22 := CompInst.spec_view_mr lenient.

Theorem l22_excess :
  Excess r_l22 (S (length (x_l22 false))) (x_l22 false) 1 /\
  Exact r_l22 (S (length (x_l22 true))) (x_l22 true) 1.
Proof. unfold Excess, Exact, r_l22. rewrite !CompInst.spec_view_mstream, !length_map. split; vm_compute; auto. Qed.

(** ** L2-3 (0.CL): the proxy's reading, two; the server's, one *)

Definition r_l23 (d : BodyDev.BodyDev) := ReqFwd.be_mr (BodyDev.be_xspec d strict).

Theorem l23_excess :
  Excess (r_l23 (BodyDev.cl0_methods [Pair.s2b "GET"])) 3 TSL2X.w_get_cl 1 /\
  Exact (ReqFwd.be_mr (ReqFwd.be_spec strict)) 3 TSL2X.w_get_cl 1.
Proof. unfold Excess, Exact, r_l23. split; vm_compute; auto. Qed.

(** ** L2-4 (nginx proxy_pass with a variable): one write, two requests *)

Definition r_l24 := NgxNgx.ngx_mr NgxNgx.lim0 NgxNgx.no_early.
Definition x_l24 : bytes := ReqFwd.qw_bytes NgxNgx.uri_write.

Theorem l24_common : CompStream.mstream r_l24 4 x_l24 = NgxNgx.rd1 x_l24.
Proof. vm_compute. reflexivity. Qed.

Theorem l24_excess : Excess r_l24 4 x_l24 1.
Proof. unfold Excess. rewrite l24_common. vm_compute. auto. Qed.

(** ** Excess and the SD 1.0 shape

    On the back ends of the TS-Σ members [MPAIR] and [MDEV], SD is
    [Refine.NoSmuggle].  Excess on the bytes of writes of the class
    refutes it: the common statement is enough for the SD step whenever
    the system is such a member.  [l21_sd] recovers [TSL2R.skip_sd]'s
    instance for [cl0_all] through it.  The other three systems are not
    of this shape (an HTTP/2 converter, a hand-written nginx write, a
    response-side consequence), which is why their SD step stays open. *)

Theorem excess_refutes (F : ReqFwd.qwrite -> Prop) be fuel ws :
  Forall F ws -> Excess (ReqFwd.be_mr be) fuel (ReqFwd.qstream ws) (length ws) -> ~ Refine.NoSmuggle F be.
Proof.
  unfold Excess. intros Hws E H. destruct (H fuel ws Hws) as (k & Hk & K).
  unfold Refine.observed in K. rewrite ReqFwd.be_stream_mstream in K. rewrite K in E.
  unfold Refine.forwarded in *. rewrite length_firstn, length_map in E.
  rewrite length_map in Hk. apply (Nat.lt_irrefl (length ws)). eapply Nat.lt_le_trans; [exact E|].
  apply Nat.le_min_r.
Qed.

Theorem l21_sd : ~ Refine.NoSmuggle Pair.ngx_front (BodyDev.be_xspec BodyDev.cl0_all strict).
Proof.
  apply (excess_refutes _ _ 3 [TSL2.kw]); [exact (Forall_cons _ (proj1 TSL2.kw_front) (Forall_nil _))|].
  exact (proj1 l21_excess).
Qed.

(** L2-4 in the same shape: the one write of the witness, read by nginx's
    back end ([ReqFwd.be_ngx]), already refutes [NoSmuggle] for the class
    that holds only this write.  This is the SD shape on a system outside
    the TS-Σ members, not SD of a member. *)
Theorem l24_shape : ~ Refine.NoSmuggle (fun w => w = NgxNgx.uri_write) (ReqFwd.be_ngx NgxNgx.lim0).
Proof.
  apply (excess_refutes _ _ 4 [NgxNgx.uri_write]); [repeat constructor|].
  unfold Excess. vm_compute. auto.
Qed.

(** [ReqFwd.be_mr] drops the close flag.  On the bytes of L2-1 and L2-3
    the strict parser does not close after the first request, so the
    common statement loses nothing there. *)
Theorem l21_l23_open :
  match Exec.spec strict x_l21 with OAccept _ _ c => c | _ => true end = false /\
  match Exec.spec strict TSL2X.w_get_cl with OAccept _ _ c => c | _ => true end = false.
Proof. split; vm_compute; reflexivity. Qed.
