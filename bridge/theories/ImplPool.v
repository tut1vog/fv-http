(** * CP: nginx with an upstream connection pool, many clients

    [ImplRaw] is one client connection and one upstream connection that
    belongs to it.  With [upstream { keepalive N; }] nginx keeps idle
    upstream connections and hands one to whichever client request comes
    next: requests from different clients share an upstream connection,
    one after the other.  The back end then reads, on one connection,
    bytes that nginx took from several clients.  The question this file
    answers is whether a back end can read a request made of one client's
    bytes and another's, or attribute one client's bytes to another.

    The model ([pst], [PStep]):

    - CP01 clients: any number ([p_nc]), each with its own byte stream,
      the [ImplRaw] client (any bytes, any split, close at any point) and
      nginx's per-connection state (buffer, [b->pos], committed requests,
      closed) ([ccl]); [PConnect] adds one;
    - CP02 upstream connections: any number ([p_nu]), each with what nginx
      wrote on it ([u_out]), the requests it carried and from which client
      ([u_fq]), the back end's reader state ([u_be], any reader [mr2]) and
      the pool state ([u_lease]); [PUpOpen] opens one;
    - CP03 the forwarding record [p_log]: (client, upstream, request) in
      the order nginx forwarded them;
    - CP04 leases: a request is forwarded only on an idle connection
      ([LIdle]), which becomes [LBusy i] for client [i]; [PRelease] returns
      it to the pool (nginx's keepalive cache, after the response);
      [PUpClose] closes it for good ([LGone]): never leased again.  A
      client holds at most one lease at a time (nginx serves one request
      per client connection at a time).

    The configuration is that of the writer ([ImplConn.cwrite_k]): HTTP/1.1
    to the back end with no [Connection] line ([proxy_http_version 1.1],
    [proxy_set_header Connection ""], [keepalive] in the upstream block),
    so a back end keeps the connection open after a request.  Writes are
    whole requests ([proxy_request_buffering on]): nginx never leaves a
    partial request on a connection it may reuse.  [CompTrace.abort_reuse_breaks]
    is why that matters.

    Results (in [ImplPool.v]):

    - CP05 [pu_reach], [pool_secure]: on every upstream connection, the
      bytes are the serialisations of the requests forwarded on it, in
      order, and the back end's requests are, position by position,
      images of those writes ([prefix_by req_sim]), standing at the end of
      a write while open;
    - CP06 [pool_tiles]: every client's committed requests tile its own
      bytes ([ImplTiles.Tiles]), with no scope premise;
    - CP03, CP07 [pool_log], [pool_isolation]: the
      record restricted to a client is that client's commits, restricted
      to an upstream it is that connection's requests; hence the k-th
      request the back end reads on connection [u] is the image of the
      k-th request forwarded on [u], which one client committed from a
      contiguous stretch of its own bytes.  No back-end request mixes two
      clients' bytes, or attributes one client's request to another;
    - CP04 [pool_lease_one], [pool_busy_last], [pool_gone_frozen];
    - CP08 [raw_embeds]: every run of [ImplRaw] is a run of the pool with
      one client and one upstream connection;
    - CP09 [pool_sat]: a run in which two clients' requests are forwarded
      on the same upstream connection and the back end reads both. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec SpRun CompSpec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  NgxPolicy InstH1 SpFull.
From FvHttp Require ChainRun NgxReq ClosePolicy.
From Stdlib Require String.
From FvNgxBridge Require ReqLineStep ReqLineUri ImplDecide ImplTarget ImplConn ImplScope ImplTiles HeaderLowcase ImplRaw.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module R := FvNgxBridge.ImplRaw.
Abbreviation zs := ReqLineStep.zs.

#[local] Opaque D.lim.

(** ** Indexed state *)

Definition fset {X} (f : nat -> X) (i : nat) (x : X) : nat -> X := fun j => if Nat.eqb j i then x else f j.

Lemma fset_eq {X} (f : nat -> X) i x : fset f i x i = x.
Proof. unfold fset. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma fset_ne {X} (f : nat -> X) i x j : j <> i -> fset f i x j = f j.
Proof. intros H. unfold fset. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.

(** A client connection: [ImplRaw]'s client and nginx's state for it. *)
Record ccl := CC { c_k : R.rk; c_in : list Z; c_pos : nat; c_reqs : list D.creq; c_closed : bool }.

Inductive lease := LIdle | LBusy (i : nat) | LGone.

(** An upstream connection: requests forwarded on it with their client,
    the bytes nginx wrote, the back end, the pool state. *)
Record cup := CU { u_fq : list (nat * D.creq); u_out : list Z; u_be : I.ust; u_lease : lease }.

Record pst := PS { p_nc : nat; p_cl : nat -> ccl; p_nu : nat; p_up : nat -> cup;
                   p_log : list (nat * nat * D.creq) }.

Definition cfresh : ccl := CC (R.RK [] false 0) [] 0 [] false.
Definition ufresh : cup := CU [] [] (I.U 0 [] 0 false) LIdle.
Definition pinit : pst := PS 0 (fun _ => cfresh) 0 (fun _ => ufresh) [].

Definition ccbuf (x : ccl) : list Z := skipn (c_pos x) (c_in x).
Definition uavail (x : cup) : bytes :=
  firstn (I.u_dlv (u_be x) - I.u_pos (u_be x)) (skipn (I.u_pos (u_be x)) (D.bs (u_out x))).

Definition owner_is (i : nat) (e : nat * nat * D.creq) : bool := Nat.eqb (fst (fst e)) i.
Definition up_is (u : nat) (e : nat * nat * D.creq) : bool := Nat.eqb (snd (fst e)) u.
Definition fq_entry (e : nat * nat * D.creq) : nat * D.creq := (fst (fst e), snd e).

Section Pool.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Definition setc (p : pst) (i : nat) (x : ccl) : pst := PS (p_nc p) (fset (p_cl p) i x) (p_nu p) (p_up p) (p_log p).
  Definition setu (p : pst) (u : nat) (y : cup) : pst := PS (p_nc p) (p_cl p) (p_nu p) (fset (p_up p) u y) (p_log p).
  Definition setk (x : ccl) (k : R.rk) : ccl := CC k (c_in x) (c_pos x) (c_reqs x) (c_closed x).
  Definition setbe (y : cup) (b : I.ust) : cup := CU (u_fq y) (u_out y) b (u_lease y).
  Definition setl (y : cup) (l : lease) : cup := CU (u_fq y) (u_out y) (u_be y) l.

  (** nginx commits [q] from client [i] and forwards it on [u], writing [w]. *)
  Definition commit (p : pst) (i u : nat) (q : D.creq) (r : list Z) (c : bool) (w : list Z) : pst :=
    let x := p_cl p i in
    let y := p_up p u in
    PS (p_nc p)
       (fset (p_cl p) i (CC (c_k x) (c_in x) (c_pos x + (length (ccbuf x) - length r)) (c_reqs x ++ [q]) c))
       (p_nu p)
       (fset (p_up p) u (CU (u_fq y ++ [(i, q)]) (u_out y ++ w) (u_be y) (LBusy i)))
       (p_log p ++ [(i, u, q)]).

  Definition FreeOf (p : pst) (i : nat) : Prop := forall v, v < p_nu p -> u_lease (p_up p v) <> LBusy i.

  Inductive PStep : pst -> pst -> Prop :=
  (* connections opened *)
  | PConnect p : PStep p (PS (Datatypes.S (p_nc p)) (fset (p_cl p) (p_nc p) cfresh) (p_nu p) (p_up p) (p_log p))
  | PUpOpen p : PStep p (PS (p_nc p) (p_cl p) (Datatypes.S (p_nu p)) (fset (p_up p) (p_nu p) ufresh) (p_log p))
  (* a client: any bytes, a close, the network *)
  | PSend p i b : i < p_nc p -> R.r_fclosed (c_k (p_cl p i)) = false ->
      PStep p (setc p i (setk (p_cl p i) (R.RK (R.r_wire (c_k (p_cl p i)) ++ b) false (R.r_net (c_k (p_cl p i))))))
  | PFin p i : i < p_nc p -> R.r_fclosed (c_k (p_cl p i)) = false ->
      PStep p (setc p i (setk (p_cl p i) (R.RK (R.r_wire (c_k (p_cl p i))) true (R.r_net (c_k (p_cl p i))))))
  | PNet p i d : i < p_nc p -> R.r_net (c_k (p_cl p i)) <= d -> d <= length (R.r_wire (c_k (p_cl p i))) ->
      PStep p (setc p i (setk (p_cl p i) (R.RK (R.r_wire (c_k (p_cl p i))) (R.r_fclosed (c_k (p_cl p i))) d)))
  (* nginx, client side *)
  | PRecv p i d : i < p_nc p -> c_closed (p_cl p i) = false ->
      length (c_in (p_cl p i)) <= d -> d <= R.r_net (c_k (p_cl p i)) ->
      PStep p (setc p i (CC (c_k (p_cl p i))
                 (c_in (p_cl p i) ++ zs (firstn (d - length (c_in (p_cl p i)))
                                            (skipn (length (c_in (p_cl p i))) (R.r_wire (c_k (p_cl p i))))))
                 (c_pos (p_cl p i)) (c_reqs (p_cl p i)) false))
  | PAccept p i u q r c : i < p_nc p -> u < p_nu p -> c_closed (p_cl p i) = false ->
      D.c_req early (ccbuf (p_cl p i)) = D.CAcc q r c -> T.c_em (ccbuf (p_cl p i)) = false ->
      u_lease (p_up p u) = LIdle -> FreeOf p i ->
      PStep p (commit p i u q r c
                 (I.cwrite_k hostv (T.set_t q (T.c_uri (ccbuf (p_cl p i)))) (HeaderLowcase.c_keys (ccbuf (p_cl p i)))))
  (* [empty_path_in_uri]: the target nginx rebuilds is not modelled *)
  | PAcceptEm p i u q r c w : i < p_nc p -> u < p_nu p -> c_closed (p_cl p i) = false ->
      D.c_req early (ccbuf (p_cl p i)) = D.CAcc q r c -> T.c_em (ccbuf (p_cl p i)) = true ->
      u_lease (p_up p u) = LIdle -> FreeOf p i ->
      PStep p (commit p i u q r c w)
  | PReject p i : i < p_nc p -> c_closed (p_cl p i) = false -> D.c_req early (ccbuf (p_cl p i)) = D.CRej ->
      PStep p (setc p i (CC (c_k (p_cl p i)) (c_in (p_cl p i)) (c_pos (p_cl p i)) (c_reqs (p_cl p i)) true))
  | PClose p i : i < p_nc p ->
      PStep p (setc p i (CC (c_k (p_cl p i)) (c_in (p_cl p i)) (c_pos (p_cl p i)) (c_reqs (p_cl p i)) true))
  (* the pool *)
  | PRelease p u i : u < p_nu p -> u_lease (p_up p u) = LBusy i -> PStep p (setu p u (setl (p_up p u) LIdle))
  | PUpClose p u : u < p_nu p -> PStep p (setu p u (setl (p_up p u) LGone))
  (* the back end on connection [u] *)
  | PUDeliver p u d : u < p_nu p -> I.u_dlv (u_be (p_up p u)) <= d -> d <= length (u_out (p_up p u)) ->
      PStep p (setu p u (setbe (p_up p u)
                 (I.U d (I.u_got (u_be (p_up p u))) (I.u_pos (u_be (p_up p u))) (I.u_bclosed (u_be (p_up p u))))))
  | PURead p u q r c : u < p_nu p -> I.u_bclosed (u_be (p_up p u)) = false -> mr2 (uavail (p_up p u)) = MAcc q r c ->
      PStep p (setu p u (setbe (p_up p u)
                 (I.U (I.u_dlv (u_be (p_up p u))) (I.u_got (u_be (p_up p u)) ++ [q])
                      (I.u_pos (u_be (p_up p u)) + (length (uavail (p_up p u)) - length r)) c)))
  | PURej p u : u < p_nu p -> I.u_bclosed (u_be (p_up p u)) = false -> mr2 (uavail (p_up p u)) = MRej ->
      PStep p (setu p u (setbe (p_up p u)
                 (I.U (I.u_dlv (u_be (p_up p u))) (I.u_got (u_be (p_up p u))) (I.u_pos (u_be (p_up p u))) true)))
  | PUClose p u : u < p_nu p ->
      PStep p (setu p u (setbe (p_up p u)
                 (I.U (I.u_dlv (u_be (p_up p u))) (I.u_got (u_be (p_up p u))) (I.u_pos (u_be (p_up p u))) true))).

  Inductive PReach : pst -> Prop :=
  | PRInit : PReach pinit
  | PRStep p p' : PReach p -> PStep p p' -> PReach p'.
End Pool.

(** ** Invariants that need no scope *)

Section Inv.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Definition cwire (x : ccl) : bytes := R.r_wire (c_k x).

  (** A client connection: nginx's buffer is a prefix of the client's
      bytes, and its commits tile them up to [b->pos] ([ImplRaw.RTiles]). *)
  Definition CI (x : ccl) : Prop :=
    c_in x = zs (firstn (length (c_in x)) (cwire x)) /\
    length (c_in x) <= R.r_net (c_k x) /\ R.r_net (c_k x) <= length (cwire x) /\
    c_pos x <= length (c_in x) /\
    ImplTiles.Tiles early (cwire x) 0 (c_reqs x) (c_pos x).

  Definition PI (p : pst) : Prop :=
    (forall i, i < p_nc p -> CI (p_cl p i)) /\
    (forall e, In e (p_log p) -> fst (fst e) < p_nc p /\ snd (fst e) < p_nu p) /\
    (forall i, i < p_nc p -> map snd (filter (owner_is i) (p_log p)) = c_reqs (p_cl p i)) /\
    (forall u, u < p_nu p -> map fq_entry (filter (up_is u) (p_log p)) = u_fq (p_up p u)) /\
    (forall u i, u < p_nu p -> u_lease (p_up p u) = LBusy i ->
       i < p_nc p /\ exists q fq0, u_fq (p_up p u) = fq0 ++ [(i, q)]) /\
    (forall u v i, u < p_nu p -> v < p_nu p -> u_lease (p_up p u) = LBusy i -> u_lease (p_up p v) = LBusy i -> u = v).

  Lemma filter_none {X} (f : X -> bool) l : (forall e, In e l -> f e = false) -> filter f l = [].
  Proof.
    induction l as [|a l IH]; intros H; [reflexivity|]. cbn. rewrite (H a (or_introl eq_refl)).
    apply IH. intros e He. apply H. right. exact He.
  Qed.

  Lemma pi_init : PI pinit.
  Proof.
    unfold PI, pinit. cbn. repeat split; intros; try lia; try contradiction.
    all: try (exfalso; lia).
  Qed.

  Lemma pi_connect p : PI p -> PI (PS (Datatypes.S (p_nc p)) (fset (p_cl p) (p_nc p) cfresh) (p_nu p) (p_up p) (p_log p)).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6). unfold PI; cbn [p_nc p_cl p_nu p_up p_log].
    split; [|split; [|split; [|split; [|split]]]].
    - intros j Hj. destruct (Nat.eq_dec j (p_nc p)) as [->|Ne].
      + rewrite fset_eq. unfold CI, cfresh, cwire. cbn. repeat split; lia.
      + rewrite fset_ne by exact Ne. apply H1. lia.
    - intros e He. destruct (H2 e He). lia.
    - intros j Hj. destruct (Nat.eq_dec j (p_nc p)) as [->|Ne].
      + rewrite fset_eq. rewrite filter_none; [reflexivity|]. intros e He. unfold owner_is.
        apply Nat.eqb_neq. destruct (H2 e He). lia.
      + rewrite fset_ne by exact Ne. apply H3. lia.
    - exact H4.
    - intros u i Hu Hl. destruct (H5 u i Hu Hl) as [Hi Hq]. split; [lia|exact Hq].
    - exact H6.
  Qed.

  Lemma pi_upopen p : PI p -> PI (PS (p_nc p) (p_cl p) (Datatypes.S (p_nu p)) (fset (p_up p) (p_nu p) ufresh) (p_log p)).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6). unfold PI; cbn [p_nc p_cl p_nu p_up p_log].
    split; [exact H1|split; [|split; [exact H3|split; [|split]]]].
    - intros e He. destruct (H2 e He). lia.
    - intros u Hu. destruct (Nat.eq_dec u (p_nu p)) as [->|Ne].
      + rewrite fset_eq. rewrite filter_none; [reflexivity|]. intros e He. unfold up_is.
        apply Nat.eqb_neq. destruct (H2 e He). lia.
      + rewrite fset_ne by exact Ne. apply H4. lia.
    - intros u i Hu Hl. destruct (Nat.eq_dec u (p_nu p)) as [->|Ne].
      + rewrite fset_eq in Hl. discriminate Hl.
      + rewrite fset_ne in Hl |- * by exact Ne. apply (H5 u i ltac:(lia) Hl).
    - intros u v i Hu Hv Lu Lv.
      destruct (Nat.eq_dec u (p_nu p)) as [->|Nu]; [rewrite fset_eq in Lu; discriminate Lu|].
      destruct (Nat.eq_dec v (p_nu p)) as [->|Nv]; [rewrite fset_eq in Lv; discriminate Lv|].
      rewrite fset_ne in Lu by exact Nu. rewrite fset_ne in Lv by exact Nv. apply (H6 u v i); lia || assumption.
  Qed.

  (** A step on one client connection that keeps its commits. *)
  Lemma pi_setc p i x : PI p -> i < p_nc p -> CI x -> c_reqs x = c_reqs (p_cl p i) -> PI (setc p i x).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6) Hi Cx Rx. unfold PI, setc; cbn [p_nc p_cl p_nu p_up p_log].
    split; [|split; [exact H2|split; [|split; [exact H4|split; [exact H5|exact H6]]]]].
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|Ne]; [rewrite fset_eq; exact Cx|rewrite fset_ne by exact Ne; auto].
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|Ne]; [rewrite fset_eq, Rx; auto|rewrite fset_ne by exact Ne; auto].
  Qed.

  (** A step on one upstream connection that keeps its requests and gives
      no new lease. *)
  Lemma pi_setu p u y : PI p -> u < p_nu p -> u_fq y = u_fq (p_up p u) ->
    (u_lease y = u_lease (p_up p u) \/ forall i, u_lease y <> LBusy i) -> PI (setu p u y).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6) Hu Fy Ly. unfold PI, setu; cbn [p_nc p_cl p_nu p_up p_log].
    split; [exact H1|split; [exact H2|split; [exact H3|split; [|split]]]].
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq, Fy; auto|rewrite fset_ne by exact Ne; auto].
    - intros v i Hv Hl. destruct (Nat.eq_dec v u) as [->|Ne].
      + rewrite fset_eq in Hl |- *. rewrite Fy. destruct Ly as [Ly|Ly]; [rewrite Ly in Hl; exact (H5 u i Hu Hl)|exfalso; exact (Ly i Hl)].
      + rewrite fset_ne in Hl |- * by exact Ne. exact (H5 v i Hv Hl).
    - intros v1 v2 i Hv1 Hv2 L1 L2.
      assert (G : forall v, v < p_nu p -> u_lease (fset (p_up p) u y v) = LBusy i -> u_lease (p_up p v) = LBusy i).
      { intros v Hv Hl. destruct (Nat.eq_dec v u) as [->|Ne].
        - rewrite fset_eq in Hl. destruct Ly as [Ly|Ly]; [congruence|exfalso; exact (Ly i Hl)].
        - rewrite fset_ne in Hl by exact Ne. exact Hl. }
      exact (H6 v1 v2 i Hv1 Hv2 (G v1 Hv1 L1) (G v2 Hv2 L2)).
  Qed.

  Lemma filter_snoc {X} (f : X -> bool) l a : filter f (l ++ [a]) = filter f l ++ (if f a then [a] else []).
  Proof. rewrite filter_app. cbn. destruct (f a); reflexivity. Qed.

  (** A commit: client [i] commits [q] and nginx forwards it on the idle
      connection [u]. *)
  Lemma pi_commit p i u q r c w : PI p -> i < p_nc p -> u < p_nu p -> u_lease (p_up p u) = LIdle -> FreeOf p i ->
    CI (CC (c_k (p_cl p i)) (c_in (p_cl p i)) (c_pos (p_cl p i) + (length (ccbuf (p_cl p i)) - length r))
           (c_reqs (p_cl p i) ++ [q]) c) ->
    PI (commit p i u q r c w).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6) Hi Hu Li Fr Cx. unfold PI, commit; cbn [p_nc p_cl p_nu p_up p_log].
    split; [|split; [|split; [|split; [|split]]]].
    - intros j Hj. destruct (Nat.eq_dec j i) as [->|Ne]; [rewrite fset_eq; exact Cx|rewrite fset_ne by exact Ne; auto].
    - intros e He. apply in_app_or in He as [He|[<-|[]]]; [exact (H2 e He)|cbn; lia].
    - intros j Hj. rewrite filter_snoc, map_app. unfold owner_is at 2. cbn [fst].
      destruct (Nat.eq_dec j i) as [->|Ne].
      + rewrite Nat.eqb_refl, fset_eq. cbn [c_reqs map snd]. rewrite (H3 i Hi). reflexivity.
      + rewrite fset_ne by exact Ne. assert (Ne' : (i =? j) = false) by (apply Nat.eqb_neq; congruence).
        rewrite Ne', app_nil_r. auto.
    - intros v Hv. rewrite filter_snoc, map_app. unfold up_is at 2. cbn [fst snd].
      destruct (Nat.eq_dec v u) as [->|Ne].
      + rewrite Nat.eqb_refl, fset_eq. cbn [u_fq map fq_entry fst snd]. rewrite (H4 u Hu). reflexivity.
      + rewrite fset_ne by exact Ne. assert (Ne' : (u =? v) = false) by (apply Nat.eqb_neq; congruence).
        rewrite Ne', app_nil_r. auto.
    - intros v j Hv Hl. destruct (Nat.eq_dec v u) as [->|Ne].
      + rewrite fset_eq in Hl |- *. cbn [u_lease u_fq] in Hl |- *. injection Hl as <-.
        split; [exact Hi|]. exists q, (u_fq (p_up p u)). reflexivity.
      + rewrite fset_ne in Hl |- * by exact Ne. exact (H5 v j Hv Hl).
    - intros v1 v2 j Hv1 Hv2 L1 L2.
      destruct (Nat.eq_dec v1 u) as [->|N1]; destruct (Nat.eq_dec v2 u) as [->|N2]; try reflexivity.
      + rewrite fset_eq in L1. rewrite fset_ne in L2 by exact N2. cbn [u_lease] in L1. injection L1 as <-.
        exfalso. exact (Fr v2 Hv2 L2).
      + rewrite fset_eq in L2. rewrite fset_ne in L1 by exact N1. cbn [u_lease] in L2. injection L2 as <-.
        exfalso. exact (Fr v1 Hv1 L1).
      + rewrite fset_ne in L1 by exact N1. rewrite fset_ne in L2 by exact N2. exact (H6 v1 v2 j Hv1 Hv2 L1 L2).
  Qed.
  (** *** Client connections, one step at a time *)

  Lemma ci_send x b : CI x -> CI (setk x (R.RK (cwire x ++ b) false (R.r_net (c_k x)))).
  Proof.
    intros (Hin & H1 & H2 & Hp & Ht). unfold CI, setk, cwire in *; cbn [c_k c_in c_pos c_reqs R.r_wire R.r_net] in *.
    rewrite I.firstn_ext_app by lia. split; [exact Hin|]. split; [lia|]. split; [rewrite length_app; lia|].
    split; [exact Hp|]. apply ImplTiles.tiles_ext. exact Ht.
  Qed.

  Lemma ci_setk x k : CI x -> R.r_wire k = cwire x -> R.r_net (c_k x) <= R.r_net k -> R.r_net k <= length (cwire x) ->
    CI (setk x k).
  Proof.
    intros (Hin & H1 & H2 & Hp & Ht) Ew L1 L2. unfold CI, setk, cwire in *; cbn [c_k c_in c_pos c_reqs] in *.
    rewrite Ew. split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Hp|exact Ht].
  Qed.

  Lemma ci_recv x d : CI x -> length (c_in x) <= d -> d <= R.r_net (c_k x) ->
    CI (CC (c_k x) (c_in x ++ zs (firstn (d - length (c_in x)) (skipn (length (c_in x)) (cwire x))))
           (c_pos x) (c_reqs x) false).
  Proof.
    intros (Hin & H1 & H2 & Hp & Ht) L1 L2. unfold CI, cwire in *; cbn [c_k c_in c_pos c_reqs] in *.
    destruct (I.recv_any_split (c_in x) (R.r_wire (c_k x)) d Hin L1 ltac:(lia)) as [E1 E2].
    rewrite E2. split; [exact E1|]. split; [lia|]. split; [lia|]. split; [lia|exact Ht].
  Qed.

  Lemma ci_closed x b : CI x -> CI (CC (c_k x) (c_in x) (c_pos x) (c_reqs x) b).
  Proof. intros H. exact H. Qed.

  Lemma ci_accept x q r c : CI x -> D.c_req early (ccbuf x) = D.CAcc q r c ->
    CI (CC (c_k x) (c_in x) (c_pos x + (length (ccbuf x) - length r)) (c_reqs x ++ [q]) c).
  Proof.
    intros (Hin & H1 & H2 & Hp & Ht) E. unfold CI, cwire in *; cbn [c_k c_in c_pos c_reqs] in *.
    destruct (ImplTiles.tiles_accept early (R.r_wire (c_k x)) (c_in x) (c_pos x) (c_reqs x) q r c
                Hin ltac:(lia) Hp Ht E) as [Tl Lp].
    split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Lp|exact Tl].
  Qed.

  (** CP01-CP04, CP06: the invariant on every reachable state, with no
      premise. *)
  Theorem pi_reach p : PReach early hostv mr2 p -> PI p.
  Proof.
    induction 1 as [|p p' _ IH St]; [exact pi_init|].
    pose proof IH as (H1 & H2 & H3 & H4 & H5 & H6).
    destruct St as [p|p|p i b Hi F|p i Hi F|p i d Hi L1 L2|p i d Hi Cl L1 L2
                   |p i u q r c Hi Hu Cl E Em Li Fr|p i u q r c w Hi Hu Cl E Em Li Fr|p i Hi Cl E|p i Hi
                   |p u i Hu Lb|p u Hu|p u d Hu L1 L2|p u q r c Hu B E|p u Hu B E|p u Hu].
    - exact (pi_connect p IH).
    - exact (pi_upopen p IH).
    - apply (pi_setc p i _ IH Hi); [exact (ci_send _ b (H1 i Hi))|reflexivity].
    - apply (pi_setc p i _ IH Hi); [|reflexivity]. destruct (H1 i Hi) as (_ & _ & L & _).
      apply ci_setk; [exact (H1 i Hi)|reflexivity|cbn; lia|cbn; exact L].
    - apply (pi_setc p i _ IH Hi); [|reflexivity]. apply ci_setk; [exact (H1 i Hi)|reflexivity|cbn; lia|cbn; exact L2].
    - apply (pi_setc p i _ IH Hi); [exact (ci_recv _ d (H1 i Hi) L1 L2)|reflexivity].
    - apply (pi_commit p i u q r c _ IH Hi Hu Li Fr). exact (ci_accept _ q r c (H1 i Hi) E).
    - apply (pi_commit p i u q r c _ IH Hi Hu Li Fr). exact (ci_accept _ q r c (H1 i Hi) E).
    - apply (pi_setc p i _ IH Hi); [exact (ci_closed _ true (H1 i Hi))|reflexivity].
    - apply (pi_setc p i _ IH Hi); [exact (ci_closed _ true (H1 i Hi))|reflexivity].
    - apply (pi_setu p u _ IH Hu); [reflexivity|right; intros j; discriminate].
    - apply (pi_setu p u _ IH Hu); [reflexivity|right; intros j; discriminate].
    - apply (pi_setu p u _ IH Hu); [reflexivity|left; reflexivity].
    - apply (pi_setu p u _ IH Hu); [reflexivity|left; reflexivity].
    - apply (pi_setu p u _ IH Hu); [reflexivity|left; reflexivity].
    - apply (pi_setu p u _ IH Hu); [reflexivity|left; reflexivity].
  Qed.
End Inv.

(** ** CP05: every upstream connection, within the theorem's scope *)

Section Up.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.

  (** What nginx writes for a forwarded request (the target it forwards). *)
  Definition wr (e : nat * D.creq) : qwrite := I.fw hostv part (T.fwq (snd e)).

  (** Connection [y] as a [CompTrace] hop. *)
  Definition betau (y : cup) : CompTrace.st byte qwrite request :=
    St byte qwrite request (map wr (u_fq y)) [] false
       (I.u_dlv (u_be y)) (I.u_got (u_be y)) (I.u_pos (u_be y)) (I.u_bclosed (u_be y)).

  Abbreviation Reach2 := (CompTrace.Reach byte qwrite request qw_bytes_sp qw_ok mr2).

  Definition UI (y : cup) : Prop :=
    u_out y = zs (flat_map qw_bytes_sp (map wr (u_fq y))) /\ Reach2 (betau y).

  Definition Bound (p : pst) : Prop :=
    forall i, i < p_nc p -> (Z.of_nat (length (cwire (p_cl p i))) < 10 ^ 64)%Z.
  Definition Scope (p : pst) : Prop :=
    forall i q, i < p_nc p -> In q (c_reqs (p_cl p i)) -> R.RawScope q = true.

  Lemma pstep_mono p p' : PStep early hostv mr2 p p' ->
    p_nc p <= p_nc p' /\ p_nu p <= p_nu p' /\
    forall i, i < p_nc p -> length (cwire (p_cl p i)) <= length (cwire (p_cl p' i)) /\
      forall q, In q (c_reqs (p_cl p i)) -> In q (c_reqs (p_cl p' i)).
  Proof.
    intros St.
    destruct St as [p|p|p i b Hi F|p i Hi F|p i d Hi L1 L2|p i d Hi Cl L1 L2
                   |p i u q r c Hi Hu Cl E Em Li Fr|p i u q r c w Hi Hu Cl E Em Li Fr|p i Hi Cl E|p i Hi
                   |p u i Hu Lb|p u Hu|p u d Hu L1 L2|p u q r c Hu B E|p u Hu B E|p u Hu];
      cbn [p_nc p_nu p_cl setc setu commit].
    all: split; [lia|]; split; [lia|]; intros j Hj.
    all: try (split; [lia|auto]).
    all: try (destruct (Nat.eq_dec j (p_nc p)) as [->|Ne]; [lia|rewrite fset_ne by exact Ne; split; [lia|auto]]).
    all: destruct (Nat.eq_dec j i) as [->|Ne];
      [rewrite fset_eq; unfold setk, cwire; cbn [c_k c_reqs R.r_wire];
       try (rewrite length_app); split; [lia|]; intros q0 Hq0; try (apply in_or_app; left); exact Hq0
      |rewrite fset_ne by exact Ne; split; [lia|auto]].
  Qed.

  Lemma uavail_eq y : u_out y = zs (flat_map qw_bytes_sp (map wr (u_fq y))) ->
    uavail y = avail byte qwrite request qw_bytes_sp (betau y).
  Proof.
    intros Ho. unfold uavail, avail, wire, betau. cbn [s_dlv s_pos s_fwd s_tail].
    rewrite Ho, D.bs_zs, app_nil_r. reflexivity.
  Qed.

  Lemma ui_fresh : UI ufresh.
  Proof. split; [reflexivity|]. apply RInit. Qed.

  Theorem pu_reach p : PReach early hostv mr2 p -> Bound p -> Scope p -> forall u, u < p_nu p -> UI (p_up p u).
  Proof.
    induction 1 as [|p p' Rp IH St]; intros Bd Sc; [intros u Hu; cbn in Hu; lia|].
    destruct (pstep_mono p p' St) as (Mc & Mu & Mi).
    assert (Bd0 : Bound p) by (intros i Hi; destruct (Mi i Hi) as [L _]; pose proof (Bd i ltac:(lia)); lia).
    assert (Sc0 : Scope p) by (intros i q Hi Hq; destruct (Mi i Hi) as [_ M]; exact (Sc i q ltac:(lia) (M q Hq))).
    specialize (IH Bd0 Sc0).
    pose proof (pi_reach early hostv mr2 p Rp) as (H1 & _).
    destruct St as [p|p|p i b Hi F|p i Hi F|p i d Hi L1 L2|p i d Hi Cl L1 L2
                   |p i u q r c Hi Hu Cl E Em Li Fr|p i u q r c w Hi Hu Cl E Em Li Fr|p i Hi Cl E|p i Hi
                   |p u i Hu Lb|p u Hu|p u d Hu L1 L2|p u q r c Hu B E|p u Hu B E|p u Hu];
      cbn [p_nc p_nu p_up setc setu commit] in *; try exact IH.
    - (* a new upstream connection *)
      intros v Hv. destruct (Nat.eq_dec v (p_nu p)) as [->|Ne]; [rewrite fset_eq; exact ui_fresh|].
      rewrite fset_ne by exact Ne. apply IH. lia.
    - (* accept: forward on [u] *)
      intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      rewrite fset_eq. destruct (IH u Hu) as [Ho R2]. destruct (H1 i Hi) as (Hin & L1 & L2 & Lp & _).
      set (x := p_cl p i) in *.
      set (x0 := ImplTiles.sl (cwire x) (c_pos x) (length (c_in x))).
      assert (Eb : ccbuf x = zs x0) by (exact (ImplTiles.cbuf_sl _ _ _ Hin)).
      rewrite Eb in E, Em |- *.
      assert (Fw : R.FromWire early (cwire x) q) by (exists (c_pos x), (length (c_in x)), r, c; split; [lia|split; [lia|exact E]]).
      assert (Hs : R.RawScope q = true).
      { apply (Sc i q Hi). cbn [p_cl commit]. rewrite fset_eq. cbn [c_reqs]. apply in_or_app. right. left. reflexivity. }
      destruct (R.fwdable_from_wire early hostv Hc (cwire x) q (Bd0 i Hi) Fw Hs) as [Ok Bdy].
      destruct (I.c_req_enc_shape early x0 q r c E) as [Enq _].
      assert (Ew : I.cwrite_k hostv (T.set_t q (T.c_uri (zs x0))) (HeaderLowcase.c_keys (zs x0)) =
                   zs (qw_bytes_sp (wr (i, q)))).
      { rewrite (I.cwrite_k_bridge early hostv x0 q r c _ E), (proj1 (T.c_uri_bridge _ _ _ _ _ E)).
        exact (I.cwrite_bridge hostv part (T.fwq q) (R.enc_fwq q Enq) (proj1 Hc) Bdy). }
      split; cbn [u_out u_fq u_be].
      + rewrite Ew, Ho, map_app, flat_map_app. cbn [map flat_map]. rewrite app_nil_r, ReqLineStep.zs_app. reflexivity.
      + unfold betau in *. cbn [u_fq u_be]. eapply CompTrace.RStep; [exact R2|]. rewrite map_app. cbn [map].
        apply SWrite; [exact (fwd_of_ok hostv true part (D.areq (T.fwq q)) Hp Ok)|reflexivity].
    - (* accept, empty path: outside the scope *)
      exfalso. destruct (H1 i Hi) as (Hin & _).
      unfold ccbuf in E, Em. rewrite (ImplTiles.cbuf_sl _ _ _ Hin) in E, Em. rewrite (proj2 (T.c_uri_bridge _ _ _ _ _ E)) in Em.
      assert (Hs : R.RawScope q = true).
      { apply (Sc i q Hi). cbn [p_cl commit]. rewrite fset_eq. cbn [c_reqs]. apply in_or_app. right. left. reflexivity. }
      unfold R.RawScope in Hs. rewrite Em, andb_false_r in Hs. discriminate Hs.
    - (* release *)
      intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq; exact (IH u Hu)|rewrite fset_ne by exact Ne; exact (IH v Hv)].
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq; exact (IH u Hu)|rewrite fset_ne by exact Ne; exact (IH v Hv)].
    - (* the back end: delivery *)
      intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      rewrite fset_eq. destruct (IH u Hu) as [Ho R2]. split; [exact Ho|].
      unfold betau in *. cbn [setbe u_fq u_be I.u_dlv I.u_got I.u_pos I.u_bclosed] in *.
      eapply CompTrace.RStep; [exact R2|]. apply SDeliver; cbn [s_dlv]; [exact L1|].
      unfold wire. cbn [s_fwd s_tail]. rewrite app_nil_r. unfold carrier.
      rewrite Ho, I.length_zs in L2. exact L2.
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      rewrite fset_eq. destruct (IH u Hu) as [Ho R2]. split; [exact Ho|].
      pose proof (uavail_eq _ Ho) as Ea. rewrite Ea in E |- *.
      unfold betau in *. cbn [setbe u_fq u_be I.u_dlv I.u_got I.u_pos I.u_bclosed] in *.
      eapply CompTrace.RStep; [exact R2|]. apply SReadAcc; [exact B|exact E].
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      rewrite fset_eq. destruct (IH u Hu) as [Ho R2]. split; [exact Ho|].
      pose proof (uavail_eq _ Ho) as Ea. rewrite Ea in E.
      unfold betau in *. cbn [setbe u_fq u_be I.u_dlv I.u_got I.u_pos I.u_bclosed] in *.
      eapply CompTrace.RStep; [exact R2|]. apply SReadRej; [exact B|exact E].
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      rewrite fset_eq. destruct (IH u Hu) as [Ho R2]. split; [exact Ho|].
      unfold betau in *. cbn [setbe u_fq u_be I.u_dlv I.u_got I.u_pos I.u_bclosed] in *.
      eapply CompTrace.RStep; [exact R2|]. apply SBClose.
  Qed.
End Up.

(** ** The theorems *)

Lemma forall2_nth {X Y} (Rl : X -> Y -> Prop) l1 l2 : Forall2 Rl l1 l2 ->
  forall k a, nth_error l1 k = Some a -> exists b, nth_error l2 k = Some b /\ Rl a b.
Proof.
  induction 1 as [|x y l1 l2 Rxy F IH]; intros k a Hk; [destruct k; discriminate|].
  destruct k as [|k]; cbn in Hk |- *; [injection Hk as <-; exists y; auto|exact (IH k a Hk)].
Qed.

Lemma prefix_by_nth {X Y} (Rl : X -> Y -> Prop) l1 l2 k a :
  prefix_by Rl l1 l2 -> nth_error l1 k = Some a -> exists b, nth_error l2 k = Some b /\ Rl a b.
Proof.
  intros (m & Hm & F) Hk. destruct (forall2_nth Rl _ _ F k a Hk) as (b & Hb & Rab).
  exists b. split; [|exact Rab].
  assert (Lk : k < length (firstn m l2)) by (apply nth_error_Some; congruence).
  rewrite <- (firstn_skipn m l2), nth_error_app1 by exact Lk. exact Hb.
Qed.

Section Thm.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Abbreviation PReachP := (PReach early hostv mr2).

  (** CP06: every client's commits tile its own bytes, in order, from
      byte 0 to [b->pos]; each is nginx's decision on a stretch of them.
      No scope premise. *)
  Theorem pool_tiles p i : PReachP p -> i < p_nc p ->
    ImplTiles.Tiles early (cwire (p_cl p i)) 0 (c_reqs (p_cl p i)) (c_pos (p_cl p i)).
  Proof. intros R Hi. destruct (pi_reach early hostv mr2 p R) as (H1 & _). exact (proj2 (proj2 (proj2 (proj2 (H1 i Hi))))). Qed.

  (** CP03: the forwarding record restricted to a client is that client's
      commits, in order; restricted to an upstream connection it is the
      requests forwarded on it, in order; every entry names a client and
      a connection that exist. *)
  Theorem pool_log p : PReachP p ->
    (forall e, In e (p_log p) -> fst (fst e) < p_nc p /\ snd (fst e) < p_nu p) /\
    (forall i, i < p_nc p -> map snd (filter (owner_is i) (p_log p)) = c_reqs (p_cl p i)) /\
    (forall u, u < p_nu p -> map fq_entry (filter (up_is u) (p_log p)) = u_fq (p_up p u)).
  Proof. intros R. destruct (pi_reach early hostv mr2 p R) as (_ & H2 & H3 & H4 & _). auto. Qed.

  (** CP04: a client holds at most one connection; a busy connection last
      carried that client's request. *)
  Theorem pool_lease_one p u v i : PReachP p -> u < p_nu p -> v < p_nu p ->
    u_lease (p_up p u) = LBusy i -> u_lease (p_up p v) = LBusy i -> u = v.
  Proof. intros R. destruct (pi_reach early hostv mr2 p R) as (_ & _ & _ & _ & _ & H6). apply H6. Qed.

  Theorem pool_busy_last p u i : PReachP p -> u < p_nu p -> u_lease (p_up p u) = LBusy i ->
    i < p_nc p /\ exists q fq0, u_fq (p_up p u) = fq0 ++ [(i, q)].
  Proof. intros R. destruct (pi_reach early hostv mr2 p R) as (_ & _ & _ & _ & H5 & _). apply H5. Qed.

  (** A closed connection is never used again. *)
  Lemma pstep_gone p p' u : PStep early hostv mr2 p p' -> u < p_nu p -> u_lease (p_up p u) = LGone ->
    u_lease (p_up p' u) = LGone /\ u_fq (p_up p' u) = u_fq (p_up p u) /\ u_out (p_up p' u) = u_out (p_up p u).
  Proof.
    intros St Hu Lg.
    destruct St as [p|p|p i b Hi F|p i Hi F|p i d Hi L1 L2|p i d Hi Cl L1 L2
                   |p i v q r c Hi Hv Cl E Em Li Fr|p i v q r c w Hi Hv Cl E Em Li Fr|p i Hi Cl E|p i Hi
                   |p v i Hv Lb|p v Hv|p v d Hv L1 L2|p v q r c Hv B E|p v Hv B E|p v Hv];
      cbn [p_up setc setu commit]; auto.
    - rewrite fset_ne by lia. auto.
    - destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|rewrite fset_ne by exact Ne; auto].
    - destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|rewrite fset_ne by exact Ne; auto].
    - destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|rewrite fset_ne by exact Ne; auto].
    - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; auto|rewrite fset_ne by exact Ne; auto].
    - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; auto|rewrite fset_ne by exact Ne; auto].
    - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; auto|rewrite fset_ne by exact Ne; auto].
    - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; auto|rewrite fset_ne by exact Ne; auto].
    - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; auto|rewrite fset_ne by exact Ne; auto].
  Qed.

  Inductive PStar : pst -> pst -> Prop :=
  | PS0 p : PStar p p
  | PS1 p p' p'' : PStep early hostv mr2 p p' -> PStar p' p'' -> PStar p p''.

  Lemma pstep_nu p p' : PStep early hostv mr2 p p' -> p_nu p <= p_nu p'.
  Proof. intros St. destruct St; cbn; lia. Qed.

  Theorem pool_gone_frozen p p' u : PStar p p' -> u < p_nu p -> u_lease (p_up p u) = LGone ->
    u_lease (p_up p' u) = LGone /\ u_fq (p_up p' u) = u_fq (p_up p u) /\ u_out (p_up p' u) = u_out (p_up p u).
  Proof.
    induction 1 as [p|p p1 p2 St _ IH]; intros Hu Lg; [auto|].
    destruct (pstep_gone p p1 u St Hu Lg) as (L1 & F1 & O1).
    pose proof (pstep_nu p p1 St).
    destruct (IH ltac:(lia) L1) as (L2 & F2 & O2). rewrite F2, O2, F1, O1. auto.
  Qed.
End Thm.

Section Secure.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).

  Abbreviation mr := (spec_full_mr prof).

  (** CP05: within the scope ([HostCfg], every client connection shorter
      than 10^64 bytes, every committed request in [RawScope]), on every
      upstream connection the bytes are the serialisations of the
      requests forwarded on it, the back end's requests are, position by
      position, images of those writes, and while open it stands at the
      end of a write. *)
  Theorem pool_secure p u :
    S.HostCfg hostv -> (forall b, concat (part b) = b) ->
    PReach early hostv mr p -> Bound p -> Scope p -> u < p_nu p ->
    let ws := map (wr hostv part) (u_fq (p_up p u)) in
    D.bs (u_out (p_up p u)) = flat_map qw_bytes_sp ws /\
    prefix_by req_sim (I.u_got (u_be (p_up p u))) (map qw_full ws) /\
    (I.u_bclosed (u_be (p_up p u)) = false ->
       I.u_pos (u_be (p_up p u)) = length (flat_map qw_bytes_sp (firstn (length (I.u_got (u_be (p_up p u)))) ws))).
  Proof.
    intros Hc Hp R Bd Sc Hu ws.
    destruct (pu_reach early hostv part mr Hc Hp p R Bd Sc u Hu) as [Ho R2].
    pose proof (trace_safe byte qwrite request request qw_bytes_sp qw_full req_sim qw_ok mr
                  (spec_full_tr_sp prof) (spec_full_stable prof) _ R2) as (_ & Pf & Bp & _).
    unfold betau in Pf, Bp. cbn [s_got s_fwd s_bclosed s_pos] in Pf, Bp.
    split; [rewrite Ho; apply D.bs_zs|]. split; [exact Pf|].
    intros B. rewrite (Bp B). reflexivity.
  Qed.

  (** CP07: client isolation.  The k-th request the back end reads on an
      upstream connection is the image of the k-th request forwarded on
      it; that request was committed by exactly one client [i], is one of
      [i]'s commits, and is nginx's decision on a contiguous stretch of
      [i]'s own bytes.  So no back-end request is made of two clients'
      bytes, and none is attributed to a client that did not send it. *)
  Theorem pool_isolation p u k a :
    S.HostCfg hostv -> (forall b, concat (part b) = b) ->
    PReach early hostv mr p -> Bound p -> Scope p -> u < p_nu p ->
    nth_error (I.u_got (u_be (p_up p u))) k = Some a ->
    exists i q, nth_error (filter (up_is u) (p_log p)) k = Some (i, u, q) /\
      i < p_nc p /\ In q (c_reqs (p_cl p i)) /\ R.FromWire early (cwire (p_cl p i)) q /\
      req_sim a (qw_full (I.fw hostv part (T.fwq q))).
  Proof.
    intros Hc Hp R Bd Sc Hu Ha.
    destruct (pool_secure p u Hc Hp R Bd Sc Hu) as (_ & Pf & _).
    destruct (prefix_by_nth _ _ _ k a Pf Ha) as (b & Hb & Sim).
    destruct (pool_log early hostv mr p R) as (L1 & L2 & L3).
    rewrite <- (L3 u Hu), !map_map in Hb. rewrite nth_error_map in Hb.
    destruct (nth_error (filter (up_is u) (p_log p)) k) as [[[i v] q]|] eqn:E; [|discriminate].
    cbn in Hb. injection Hb as <-.
    assert (Ein : In (i, v, q) (filter (up_is u) (p_log p))) by (exact (nth_error_In _ _ E)).
    apply filter_In in Ein as [Ein Eu]. unfold up_is in Eu. cbn in Eu. apply Nat.eqb_eq in Eu. subst v.
    destruct (L1 _ Ein) as [Hi _]. cbn in Hi.
    assert (Hq : In q (c_reqs (p_cl p i))).
    { rewrite <- (L2 i Hi). apply in_map_iff. exists (i, u, q). split; [reflexivity|].
      apply filter_In. split; [exact Ein|]. unfold owner_is. cbn. apply Nat.eqb_refl. }
    exists i, q. split; [reflexivity|]. split; [exact Hi|]. split; [exact Hq|]. split.
    - exact (ImplTiles.tiles_slice early _ _ _ _ q (pool_tiles early hostv mr p i R Hi) Hq).
    - exact Sim.
  Qed.
End Secure.

(** ** CP08: one client, one connection is [ImplRaw] *)

Section Embed.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (mr2 : mreader request byte).

  (** [p] is the pool with client 0 and upstream connection 0 in the
      state of the [ImplRaw] connection [c]: same client bytes and nginx
      client state, same bytes written upstream, same back end; the
      connection is idle between requests. *)
  Definition Emb (c : R.rst) (p : pst) : Prop :=
    p_nc p = 1 /\ p_nu p = 1 /\
    p_cl p 0 = CC (R.rkk c) (I.n_in (R.rn c)) (I.n_pos (R.rn c)) (I.n_reqs (R.rn c)) (I.n_closed (R.rn c)) /\
    exists fq, p_up p 0 = CU fq (I.n_out (R.rn c)) (R.ru c) LIdle /\ map snd fq = I.n_reqs (R.rn c).

  Abbreviation PR := (PReach early hostv mr2).

  Lemma emb_init : exists p, PR p /\ Emb (R.rinit) p.
  Proof.
    exists (PS 1 (fset (fun _ => cfresh) 0 cfresh) 1 (fset (fun _ => ufresh) 0 ufresh) []).
    split.
    - eapply PRStep; [eapply PRStep; [apply PRInit|apply (PConnect early hostv mr2 pinit)]|].
      exact (PUpOpen early hostv mr2 (PS 1 (fset (fun _ => cfresh) 0 cfresh) 0 (fun _ => ufresh) [])).
    - unfold Emb. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists []. split; reflexivity.
  Qed.


  (** One [ImplRaw] step from a state embedded in a reachable pool state is
      matched by pool steps to a state embedding the successor (EA2-08:
      the forward simulation, for any embedding pool state). *)
  Lemma raw_step_emb_gen (P : pst -> Prop) c c' p :
    (forall a b, P a -> PStep early hostv mr2 a b -> P b) ->
    R.RStep early hostv mr2 c c' -> P p -> Emb c p -> exists p', P p' /\ Emb c' p'.
  Proof.
    intros Clo St Rp (Nc & Nu & E1 & fq & E2 & Ef).
    assert (H0c : 0 < p_nc p) by lia. assert (H0u : 0 < p_nu p) by lia.
    destruct St as [w net n u b|w net n u|k n u d L1 L2|k n u d Cl L1 L2
                   |k n u q r cl Cl E Em|k n u q r cl w Cl E Em|k n u Cl E|k n u|k n u d L1 L2
                   |k n u q r cl B E|k n u B E|k n u];
      cbn [R.rkk R.rn R.ru] in E1, E2, Ef.
    - eexists. split; [eapply Clo; [exact Rp|apply (PSend early hostv mr2 p 0 b H0c); rewrite E1; reflexivity]|].
      unfold Emb, setc, setk; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, E1. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [reflexivity|]. exists fq. split; [exact E2|exact Ef].
    - eexists. split; [eapply Clo; [exact Rp|apply (PFin early hostv mr2 p 0 H0c); rewrite E1; reflexivity]|].
      unfold Emb, setc, setk; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, E1. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [reflexivity|]. exists fq. split; [exact E2|exact Ef].
    - eexists. split; [eapply Clo; [exact Rp|apply (PNet early hostv mr2 p 0 d H0c); rewrite E1; assumption]|].
      unfold Emb, setc, setk; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, E1. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [destruct k; reflexivity|]. exists fq. split; [exact E2|exact Ef].
    - eexists. split; [eapply Clo; [exact Rp|apply (PRecv early hostv mr2 p 0 d H0c); rewrite E1; assumption]|].
      unfold Emb, setc; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, E1. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [reflexivity|]. exists fq. split; [exact E2|exact Ef].
    - (* accept: forward on connection 0, then return it to the pool *)
      assert (Fr : FreeOf p 0) by (intros v Hv; replace v with 0 by lia; rewrite E2; discriminate).
      assert (Li : u_lease (p_up p 0) = LIdle) by (rewrite E2; reflexivity).
      assert (Eb : ccbuf (p_cl p 0) = I.cbuf n) by (rewrite E1; reflexivity).
      set (p1 := commit p 0 0 q r cl (I.cwrite_k hostv (T.set_t q (T.c_uri (ccbuf (p_cl p 0))))
                                        (HeaderLowcase.c_keys (ccbuf (p_cl p 0))))).
      assert (R1 : P p1).
      { eapply Clo; [exact Rp|]. apply (PAccept early hostv mr2 p 0 0 q r cl H0c H0u); try rewrite Eb; try assumption.
        rewrite E1. exact Cl. }
      assert (Lb : u_lease (p_up p1 0) = LBusy 0) by (unfold p1, commit; cbn [p_up u_lease]; rewrite fset_eq; reflexivity).
      exists (setu p1 0 (setl (p_up p1 0) LIdle)). split.
      { eapply Clo; [exact R1|]. exact (PRelease early hostv mr2 p1 0 0 ltac:(unfold p1; cbn; lia) Lb). }
      unfold Emb, setu, setl, p1, commit; cbn [p_nc p_nu p_cl p_up]. rewrite !fset_eq, Eb, E1, E2. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [reflexivity|].
      exists (fq ++ [(0, q)]). split; [reflexivity|]. rewrite map_app, Ef. reflexivity.
    - assert (Fr : FreeOf p 0) by (intros v Hv; replace v with 0 by lia; rewrite E2; discriminate).
      assert (Li : u_lease (p_up p 0) = LIdle) by (rewrite E2; reflexivity).
      assert (Eb : ccbuf (p_cl p 0) = I.cbuf n) by (rewrite E1; reflexivity).
      set (p1 := commit p 0 0 q r cl w).
      assert (R1 : P p1).
      { eapply Clo; [exact Rp|]. apply (PAcceptEm early hostv mr2 p 0 0 q r cl w H0c H0u); try rewrite Eb; try assumption.
        rewrite E1. exact Cl. }
      assert (Lb : u_lease (p_up p1 0) = LBusy 0) by (unfold p1, commit; cbn [p_up u_lease]; rewrite fset_eq; reflexivity).
      exists (setu p1 0 (setl (p_up p1 0) LIdle)). split.
      { eapply Clo; [exact R1|]. exact (PRelease early hostv mr2 p1 0 0 ltac:(unfold p1; cbn; lia) Lb). }
      unfold Emb, setu, setl, p1, commit; cbn [p_nc p_nu p_cl p_up]. rewrite !fset_eq, Eb, E1, E2. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [reflexivity|].
      exists (fq ++ [(0, q)]). split; [reflexivity|]. rewrite map_app, Ef. reflexivity.
    - eexists. split.
      { eapply Clo; [exact Rp|]. apply (PReject early hostv mr2 p 0 H0c); rewrite E1; assumption. }
      unfold Emb, setc; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, E1. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [reflexivity|]. exists fq. split; [exact E2|exact Ef].
    - eexists. split; [eapply Clo; [exact Rp|apply (PClose early hostv mr2 p 0 H0c)]|].
      unfold Emb, setc; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, E1. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [reflexivity|]. exists fq. split; [exact E2|exact Ef].
    - eexists. split; [eapply Clo; [exact Rp|apply (PUDeliver early hostv mr2 p 0 d H0u); rewrite E2; assumption]|].
      unfold Emb, setu, setbe; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, E2. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [exact E1|]. exists fq. split; [reflexivity|exact Ef].
    - assert (Ea : uavail (p_up p 0) = I.cavail2 n u) by (rewrite E2; reflexivity).
      eexists. split.
      { eapply Clo; [exact Rp|]. apply (PURead early hostv mr2 p 0 q r cl H0u); [rewrite E2; exact B|rewrite Ea; exact E]. }
      unfold Emb, setu, setbe; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, Ea, E2. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [exact E1|]. exists fq. split; [reflexivity|exact Ef].
    - assert (Ea : uavail (p_up p 0) = I.cavail2 n u) by (rewrite E2; reflexivity).
      eexists. split.
      { eapply Clo; [exact Rp|]. apply (PURej early hostv mr2 p 0 H0u); [rewrite E2; exact B|rewrite Ea; exact E]. }
      unfold Emb, setu, setbe; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, E2. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [exact E1|]. exists fq. split; [reflexivity|exact Ef].
    - eexists. split; [eapply Clo; [exact Rp|apply (PUClose early hostv mr2 p 0 H0u)]|].
      unfold Emb, setu, setbe; cbn [p_nc p_nu p_cl p_up]. rewrite fset_eq, E2. cbn.
      split; [exact Nc|]. split; [exact Nu|]. split; [exact E1|]. exists fq. split; [reflexivity|exact Ef].
  Qed.

  Lemma raw_step_emb c c' p : R.RStep early hostv mr2 c c' -> PR p -> Emb c p -> exists p', PR p' /\ Emb c' p'.
  Proof. apply raw_step_emb_gen. intros a b Ra St. exact (PRStep early hostv mr2 a b Ra St). Qed.

  (** Every run of [ImplRaw] is a run of the pool. *)
  Theorem raw_embeds c : R.RReach early hostv mr2 c -> exists p, PR p /\ Emb c p.
  Proof.
    induction 1 as [|c c' _ IH St]; [exact emb_init|].
    destruct IH as (p & Rp & Em). exact (raw_step_emb c c' p St Rp Em).
  Qed.
End Embed.

(** ** CP09: two clients, one connection reused *)

Module Witness.
  Import String.StringSyntax.
  Local Open Scope string_scope.

  Abbreviation never := ClosePolicy.never.
  Abbreviation hv := ChainRun.hostv_ex.
  Abbreviation pt := ChainRun.part_ex.
  Abbreviation mr := (spec_full_mr strict).

  (** Client 0 sends a POST with a body, client 1 a GET. *)
  Definition b0 : bytes := qw_bytes ChainRun.w_post.
  Definition b1 : bytes := NgxReq.req_of ["GET /b HTTP/1.1"; "Host: a"] [].

  Definition s1 : pst := PS (Datatypes.S (p_nc pinit)) (fset (p_cl pinit) (p_nc pinit) cfresh) (p_nu pinit) (p_up pinit) (p_log pinit).
  Definition s2 : pst := PS (Datatypes.S (p_nc s1)) (fset (p_cl s1) (p_nc s1) cfresh) (p_nu s1) (p_up s1) (p_log s1).
  Definition s3 : pst := PS (p_nc s2) (p_cl s2) (Datatypes.S (p_nu s2)) (fset (p_up s2) (p_nu s2) ufresh) (p_log s2).

  Definition send (p : pst) (i : nat) (b : bytes) : pst :=
    setc p i (setk (p_cl p i) (R.RK (R.r_wire (c_k (p_cl p i)) ++ b) false (R.r_net (c_k (p_cl p i))))).
  Definition net (p : pst) (i d : nat) : pst :=
    setc p i (setk (p_cl p i) (R.RK (R.r_wire (c_k (p_cl p i))) (R.r_fclosed (c_k (p_cl p i))) d)).
  Definition recv (p : pst) (i d : nat) : pst :=
    setc p i (CC (c_k (p_cl p i))
                 (c_in (p_cl p i) ++ zs (firstn (d - length (c_in (p_cl p i)))
                                            (skipn (length (c_in (p_cl p i))) (R.r_wire (c_k (p_cl p i))))))
                 (c_pos (p_cl p i)) (c_reqs (p_cl p i)) false).

  Definition s4 := send s3 0 b0.
  Definition s5 := net s4 0 (length b0).
  Definition s6 := recv s5 0 (length b0).
  Definition s7 := send s6 1 b1.
  Definition s8 := net s7 1 (length b1).
  Definition s9 := recv s8 1 (length b1).

  Definition acc_q (o : D.cout) : D.creq := match o with D.CAcc q _ _ => q | _ => D.CReq [] [] 0 [] [] end.
  Definition acc_r (o : D.cout) : list Z := match o with D.CAcc _ r _ => r | _ => [] end.
  Definition acc_c (o : D.cout) : bool := match o with D.CAcc _ _ c => c | _ => true end.

  Definition fwd (p : pst) (i u : nat) : pst :=
    let o := D.c_req never (ccbuf (p_cl p i)) in
    commit p i u (acc_q o) (acc_r o) (acc_c o)
      (I.cwrite_k hv (T.set_t (acc_q o) (T.c_uri (ccbuf (p_cl p i)))) (HeaderLowcase.c_keys (ccbuf (p_cl p i)))).

  Definition s10 := fwd s9 0 0.
  Definition s11 := setu s10 0 (setl (p_up s10 0) LIdle).
  Definition s12 := fwd s11 1 0.
  Definition s13 := setu s12 0 (setbe (p_up s12 0)
                      (I.U (length (u_out (p_up s12 0))) (I.u_got (u_be (p_up s12 0)))
                           (I.u_pos (u_be (p_up s12 0))) (I.u_bclosed (u_be (p_up s12 0))))).

  Definition acc_a (o : mres request byte) : request := match o with MAcc a _ _ => a | _ => mkRequest [] [] (0, 0) [] [] [] end.
  Definition acc_b (o : mres request byte) : bytes := match o with MAcc _ r _ => r | _ => [] end.
  Definition acc_cb (o : mres request byte) : bool := match o with MAcc _ _ c => c | _ => true end.

  Definition read (p : pst) (u : nat) : pst :=
    let o := mr (uavail (p_up p u)) in
    setu p u (setbe (p_up p u)
      (I.U (I.u_dlv (u_be (p_up p u))) (I.u_got (u_be (p_up p u)) ++ [acc_a o])
           (I.u_pos (u_be (p_up p u)) + (length (uavail (p_up p u)) - length (acc_b o))) (acc_cb o))).

  Definition s14 := read s13 0.
  Definition s15 := read s14 0.

  Abbreviation PR := (PReach never hv mr).

  Lemma dec0 : D.c_req never (ccbuf (p_cl s9 0)) =
    D.CAcc (acc_q (D.c_req never (ccbuf (p_cl s9 0)))) (acc_r (D.c_req never (ccbuf (p_cl s9 0))))
           (acc_c (D.c_req never (ccbuf (p_cl s9 0)))).
  Proof. vm_compute. reflexivity. Qed.

  Lemma dec1 : D.c_req never (ccbuf (p_cl s11 1)) =
    D.CAcc (acc_q (D.c_req never (ccbuf (p_cl s11 1)))) (acc_r (D.c_req never (ccbuf (p_cl s11 1))))
           (acc_c (D.c_req never (ccbuf (p_cl s11 1)))).
  Proof. vm_compute. reflexivity. Qed.

  Lemma rd14 : mr (uavail (p_up s13 0)) =
    MAcc (acc_a (mr (uavail (p_up s13 0)))) (acc_b (mr (uavail (p_up s13 0)))) (acc_cb (mr (uavail (p_up s13 0)))).
  Proof. vm_compute. reflexivity. Qed.

  Lemma rd15 : mr (uavail (p_up s14 0)) =
    MAcc (acc_a (mr (uavail (p_up s14 0)))) (acc_b (mr (uavail (p_up s14 0)))) (acc_cb (mr (uavail (p_up s14 0)))).
  Proof. vm_compute. reflexivity. Qed.

  (** One read by the back end, as a step (stated on any state, so that
      no unification has to evaluate the reader). *)
  Lemma read_step p u : u < p_nu p -> I.u_bclosed (u_be (p_up p u)) = false ->
    mr (uavail (p_up p u)) = MAcc (acc_a (mr (uavail (p_up p u)))) (acc_b (mr (uavail (p_up p u))))
                                  (acc_cb (mr (uavail (p_up p u)))) ->
    PStep never hv mr p (read p u).
  Proof. intros Hu B E. unfold read. cbv zeta. exact (PURead never hv mr p u _ _ _ Hu B E). Qed.

  (** Side conditions, by shape: [apply] on a goal of another shape
      would make the unifier evaluate the state, reader included. *)
  Ltac side := lazymatch goal with
               | |- _ < _ => apply Nat.ltb_lt; vm_compute; reflexivity
               | |- _ <= _ => apply Nat.leb_le; vm_compute; reflexivity
               | |- _ => vm_compute; reflexivity
               end.

  Lemma reach15 : PR s15.
  Proof.
    assert (R3 : PR s3).
    { eapply PRStep; [eapply PRStep; [eapply PRStep; [apply PRInit|apply PConnect]|apply PConnect]|apply PUpOpen]. }
    assert (R6 : PR s6).
    { eapply PRStep; [eapply PRStep; [eapply PRStep; [exact R3|]|]|].
      - apply (PSend never hv mr s3 0 b0); side.
      - apply (PNet never hv mr s4 0 (length b0)); side.
      - apply (PRecv never hv mr s5 0 (length b0)); side. }
    assert (R9 : PR s9).
    { eapply PRStep; [eapply PRStep; [eapply PRStep; [exact R6|]|]|].
      - apply (PSend never hv mr s6 1 b1); side.
      - apply (PNet never hv mr s7 1 (length b1)); side.
      - apply (PRecv never hv mr s8 1 (length b1)); side. }
    assert (R10 : PR s10).
    { eapply PRStep; [exact R9|]. unfold s10, fwd.
      apply (PAccept never hv mr s9 0 0 _ _ _); try side.
      intros v Hv. replace v with 0 by (vm_compute in Hv; lia). vm_compute. discriminate. }
    assert (R11 : PR s11).
    { eapply PRStep; [exact R10|]. apply (PRelease never hv mr s10 0 0); side. }
    assert (R12 : PR s12).
    { eapply PRStep; [exact R11|]. unfold s12, fwd.
      apply (PAccept never hv mr s11 1 0 _ _ _); try side.
      intros v Hv. replace v with 0 by (vm_compute in Hv; lia). vm_compute. discriminate. }
    assert (R13 : PR s13).
    { eapply PRStep; [exact R12|]. apply (PUDeliver never hv mr s12 0); side. }
    assert (R14 : PR s14).
    { unfold s14. refine (PRStep never hv mr s13 (read s13 0) R13 (read_step s13 0 _ _ rd14)); side. }
    unfold s15. refine (PRStep never hv mr s14 (read s14 0) R14 (read_step s14 0 _ _ rd15)); side.
  Qed.

  Lemma bound15 : Bound s15.
  Proof. intros i Hi. vm_compute in Hi. assert (i = 0 \/ i = 1) as [->| ->] by lia; vm_compute; reflexivity. Qed.

  Lemma scope15 : Scope s15.
  Proof.
    intros i q Hi Hq. vm_compute in Hi. assert (i = 0 \/ i = 1) as [->| ->] by lia;
      vm_compute in Hq; destruct Hq as [<-|[]]; vm_compute; reflexivity.
  Qed.

  Lemma host15 : S.HostCfg hv.
  Proof. split; [discriminate|vm_compute; reflexivity]. Qed.

  (** CP09: every premise of [pool_secure] and [pool_isolation] holds, and
      the run is not trivial: one upstream connection carries a request
      from client 0, then, after it went back to the pool, one from
      client 1, and the back end reads both. *)
  Theorem pool_sat :
    PR s15 /\ S.HostCfg hv /\ Bound s15 /\ Scope s15 /\
    p_nc s15 = 2 /\ p_nu s15 = 1 /\
    map fst (u_fq (p_up s15 0)) = [0; 1] /\ length (I.u_got (u_be (p_up s15 0))) = 2 /\
    map (fun e => (fst (fst e), snd (fst e))) (p_log s15) = [(0, 0); (1, 0)].
  Proof.
    split; [exact reach15|]. split; [exact host15|]. split; [exact bound15|]. split; [exact scope15|].
    vm_compute. repeat split; reflexivity.
  Qed.
End Witness.
